//! PS2 EE ELF executables

use anyhow::{Context, Result, anyhow, bail, ensure};
use object::{
    Architecture, Endianness, Object, ObjectSection, ObjectSegment, ObjectSymbol, SectionFlags,
    SectionKind, SymbolFlags, SymbolKind, SymbolScope, SymbolSection, elf,
};
use serde::{Deserialize, Serialize};

use crate::{
    obj::{
        ObjArchitecture, ObjInfo, ObjKind, ObjSection, ObjSectionKind, ObjSymbol, ObjSymbolFlagSet,
        ObjSymbolFlags, ObjSymbolKind, SectionIndex,
    },
    util::split::is_linker_generated_label,
};

pub const ELF_MAGIC: [u8; 4] = *b"\x7fELF";

/// Not disassembled
pub fn is_opaque_section(name: &str) -> bool { name.starts_with(".vu") || name == ".mfifo" }

fn section_kind(name: &str, kind: SectionKind) -> Option<ObjSectionKind> {
    Some(match kind {
        SectionKind::Text => ObjSectionKind::Code,
        SectionKind::ReadOnlyData | SectionKind::ReadOnlyString => ObjSectionKind::ReadOnlyData,
        SectionKind::Data => ObjSectionKind::Data,
        SectionKind::UninitializedData => ObjSectionKind::Bss,
        // SHF_MIPS_GPREL
        _ => match name {
            ".sbss" => ObjSectionKind::Bss,
            ".sdata" | ".lit4" | ".lit8" => ObjSectionKind::Data,
            _ => return None,
        },
    })
}

/// Over-aligning is safe at fixed addresses; under-aligning isn't
fn address_align(address: u64) -> u32 { 1 << address.trailing_zeros().min(6) }

/// SHN_ABS or a VU overlay
fn is_absolute(file: &object::File, symbol: &object::Symbol) -> Result<bool> {
    Ok(match symbol.section() {
        SymbolSection::Absolute => true,
        // some are out of range
        SymbolSection::Section(index) => match file.section_by_index(index) {
            Ok(section) => section.name()?.starts_with(".DVP.overlay"),
            Err(_) => false,
        },
        _ => false,
    })
}

fn is_marker(name: &str) -> bool {
    name == "gcc2_compiled."
        || name.starts_with("__gnu_compiled_")
        || name.starts_with("$L")
        || name == "__FRAME_BEGIN__"
}

#[derive(Serialize, Deserialize, Debug, Clone, PartialEq, Eq)]
pub struct MipsSectionConfig {
    pub name: String,
    pub start: u32,
    pub end: u32,
    /// code, data, rodata or bss
    pub kind: String,
}

#[derive(Debug, Default, Clone, Copy)]
pub struct MipsElfOptions<'a> {
    pub compiler: Option<&'a str>,
    pub sections: Option<&'a [MipsSectionConfig]>,
}

fn sections_from_segments(
    file: &object::File,
    layout: &[MipsSectionConfig],
) -> Result<Vec<ObjSection>> {
    let mut sections = Vec::with_capacity(layout.len());
    for (index, s) in layout.iter().enumerate() {
        ensure!(s.end > s.start, "mips_sections: {} ends before it starts", s.name);
        let kind = match s.kind.as_str() {
            "code" => ObjSectionKind::Code,
            "data" => ObjSectionKind::Data,
            "rodata" => ObjSectionKind::ReadOnlyData,
            "bss" => ObjSectionKind::Bss,
            other => bail!("mips_sections: {}: unknown kind {other:?}", s.name),
        };
        let (data, file_offset) = if kind == ObjSectionKind::Bss {
            (vec![], 0)
        } else {
            let segment = file
                .segments()
                .find(|seg| {
                    let file_end = seg.address() + seg.file_range().1;
                    seg.address() <= s.start as u64 && s.end as u64 <= file_end
                })
                .ok_or_else(|| {
                    anyhow!("mips_sections: {} isn't in a segment's file data", s.name)
                })?;
            let skip = (s.start as u64 - segment.address()) as usize;
            let bytes = segment.data()?;
            (
                bytes[skip..skip + (s.end - s.start) as usize].to_vec(),
                segment.file_range().0 + skip as u64,
            )
        };
        sections.push(ObjSection {
            name: s.name.clone(),
            kind,
            address: s.start as u64,
            size: (s.end - s.start) as u64,
            data,
            align: address_align(s.start as u64) as u64,
            elf_index: index as u32,
            relocations: Default::default(),
            virtual_address: Some(s.start as u64),
            file_offset,
            section_known: true,
            splits: Default::default(),
        });
    }
    Ok(sections)
}

fn reginfo_gp(file: &object::File) -> Option<u32> {
    let data = file.section_by_name(".reginfo")?.data().ok()?;
    let gp = u32::from_le_bytes(data.get(20..24)?.try_into().ok()?);
    (gp != 0).then_some(gp)
}

pub fn process_mips_elf(buf: &[u8], name: &str, options: MipsElfOptions) -> Result<ObjInfo> {
    let file = object::File::parse(buf).context("parsing MIPS ELF")?;
    ensure!(matches!(file.architecture(), Architecture::Mips), "not a MIPS ELF");
    ensure!(file.endianness() == Endianness::Little, "expected a little-endian MIPS ELF");
    ensure!(file.kind() == object::ObjectKind::Executable, "expected an ELF executable");
    let mips_gcc = match options.compiler.unwrap_or("eegcc") {
        "eegcc" | "ee-gcc" | "gcc" => true,
        "mwccps2" | "mwcc" => false,
        other => bail!("unknown mips_compiler {other:?} (eegcc, mwccps2)"),
    };

    let mut sections = Vec::new();
    let mut section_map = vec![None; file.sections().count() + 1];
    if let Some(layout) = options.sections {
        sections = sections_from_segments(&file, layout)?;
    }
    for section in file.sections().filter(|_| options.sections.is_none()) {
        let SectionFlags::Elf { sh_flags } = section.flags() else { continue };
        if sh_flags & elf::SHF_ALLOC as u64 == 0 || section.size() == 0 {
            continue;
        }
        let section_name = section.name()?;
        let Some(kind) = section_kind(section_name, section.kind()) else {
            log::debug!("Skipping section {section_name} ({:?})", section.kind());
            continue;
        };
        let data = if kind == ObjSectionKind::Bss { vec![] } else { section.data()?.to_vec() };
        section_map[section.index().0] = Some(sections.len() as SectionIndex);
        sections.push(ObjSection {
            name: section_name.to_string(),
            kind,
            address: section.address(),
            size: section.size(),
            data,
            align: section.align(),
            elf_index: sections.len() as u32,
            relocations: Default::default(),
            virtual_address: Some(section.address()),
            file_offset: section.file_range().map(|(o, _)| o).unwrap_or_default(),
            section_known: true,
            splits: Default::default(),
        });
    }

    let mut obj = ObjInfo::new(
        ObjKind::Executable,
        ObjArchitecture::Mips,
        name.to_string(),
        vec![],
        sections,
    );
    obj.entry = Some(file.entry());
    obj.mips_gcc = mips_gcc;
    obj.sda_base = reginfo_gp(&file); // a `_gp` symbol, if any, overrides it below

    // NOTYPE LOCAL is unreliable
    let mut name_counts = std::collections::HashMap::<&str, u32>::new();
    for symbol in file.symbols() {
        *name_counts.entry(symbol.name()?).or_default() += 1;
    }

    for symbol in file.symbols() {
        let sym_name = symbol.name()?;
        if sym_name == "_gp" {
            obj.sda_base = Some(symbol.address() as u32);
        }
        if is_absolute(&file, &symbol)? {
            if !sym_name.is_empty() && symbol.is_global() && symbol.kind() != SymbolKind::File {
                obj.add_symbol(
                    ObjSymbol {
                        name: sym_name.to_string(),
                        address: symbol.address(),
                        section: None,
                        flags: ObjSymbolFlagSet(ObjSymbolFlags::Global.into()),
                        kind: ObjSymbolKind::Unknown,
                        ..Default::default()
                    },
                    false,
                )
                .with_context(|| format!("adding absolute symbol {sym_name}"))?;
            }
            continue;
        }
        let SymbolSection::Section(elf_index) = symbol.section() else { continue };
        let Some(section_index) = section_map.get(elf_index.0).copied().flatten() else {
            continue;
        };
        let section = &obj.sections[section_index];
        if sym_name.is_empty() || is_marker(sym_name) {
            continue;
        }
        let kind = match symbol.kind() {
            // VU internals: st_other 0xE8
            _ if is_opaque_section(&section.name) => {
                if matches!(symbol.flags(), SymbolFlags::Elf { st_other, .. } if st_other != 0) {
                    continue;
                }
                if section.kind == ObjSectionKind::Code {
                    ObjSymbolKind::Unknown
                } else {
                    ObjSymbolKind::Object
                }
            }
            SymbolKind::Text => ObjSymbolKind::Function,
            SymbolKind::Data => ObjSymbolKind::Object,
            SymbolKind::Unknown if section.kind != ObjSectionKind::Code => ObjSymbolKind::Object,
            _ => continue,
        };
        let typed = matches!(symbol.kind(), SymbolKind::Text | SymbolKind::Data);
        let flags = match symbol.scope() {
            _ if symbol.is_weak() => ObjSymbolFlags::Weak,
            SymbolScope::Compilation if typed || name_counts[sym_name] > 1 => ObjSymbolFlags::Local,
            _ => ObjSymbolFlags::Global,
        };
        if is_linker_generated_label(sym_name) {
            // add() would merge it
            obj.symbols.add_direct(ObjSymbol {
                name: sym_name.to_string(),
                address: symbol.address(),
                section: Some(section_index),
                flags: ObjSymbolFlagSet(ObjSymbolFlags::Global.into()),
                kind: ObjSymbolKind::Unknown,
                ..Default::default()
            })?;
            continue;
        }
        obj.add_symbol(
            ObjSymbol {
                name: sym_name.to_string(),
                address: symbol.address(),
                section: Some(section_index),
                size: symbol.size(),
                size_known: symbol.size() != 0,
                flags: ObjSymbolFlagSet(flags.into()),
                kind,
                align: Some(address_align(symbol.address())),
                ..Default::default()
            },
            false,
        )
        .with_context(|| format!("adding symbol {sym_name}"))?;
    }
    if obj.sda_base.is_none() {
        bail!("MIPS ELF has no _gp symbol or .reginfo gp value");
    }
    log::debug!(
        "Loaded MIPS ELF: {} sections, {} symbols, gp {:#X}",
        obj.sections.len(),
        obj.symbols.count(),
        obj.sda_base.ok_or_else(|| anyhow!("no gp"))?
    );
    Ok(obj)
}
