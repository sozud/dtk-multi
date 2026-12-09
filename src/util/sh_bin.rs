//! Loads an SH-4 raw binary (no headers) from the config's `sh_base` and `sh_sections`.

use anyhow::{Result, bail, ensure};

use crate::{
    obj::{ObjArchitecture, ObjInfo, ObjKind, ObjSection, ObjSectionKind},
    util::mips_elf::MipsSectionConfig,
};

/// Over-aligning is safe at fixed addresses; under-aligning isn't
fn address_align(address: u64) -> u64 { 1 << address.trailing_zeros().min(5) }

pub fn process_sh_bin(
    buf: &[u8],
    name: &str,
    base: u32,
    layout: &[MipsSectionConfig],
    entry: Option<u32>,
) -> Result<ObjInfo> {
    ensure!(!layout.is_empty(), "sh_sections is empty");
    let end = base as u64 + buf.len() as u64;
    let mut sections = Vec::with_capacity(layout.len());
    let mut next = base as u64;
    for (index, s) in layout.iter().enumerate() {
        let (start, stop) = (s.start as u64, s.end as u64);
        ensure!(stop > start, "sh_sections: {} ends before it starts", s.name);
        let kind = match s.kind.as_str() {
            "code" => ObjSectionKind::Code,
            "data" => ObjSectionKind::Data,
            "rodata" => ObjSectionKind::ReadOnlyData,
            "bss" => ObjSectionKind::Bss,
            other => bail!("sh_sections: {}: unknown kind {other:?}", s.name),
        };
        let data = if kind == ObjSectionKind::Bss {
            ensure!(start >= end, "sh_sections: bss {} overlaps the file", s.name);
            vec![]
        } else {
            ensure!(
                start == next,
                "sh_sections: {} starts at {start:#X}, expected {next:#X}",
                s.name
            );
            ensure!(stop <= end, "sh_sections: {} ends past the file ({end:#X})", s.name);
            next = stop;
            buf[(start - base as u64) as usize..(stop - base as u64) as usize].to_vec()
        };
        sections.push(ObjSection {
            name: s.name.clone(),
            kind,
            address: start,
            size: stop - start,
            data,
            align: address_align(start),
            elf_index: index as u32 + 1,
            relocations: Default::default(),
            virtual_address: Some(start),
            file_offset: start.saturating_sub(base as u64),
            section_known: true,
            splits: Default::default(),
        });
    }
    ensure!(next == end, "sh_sections stop at {next:#X}, the file ends at {end:#X}");

    let mut obj =
        ObjInfo::new(ObjKind::Executable, ObjArchitecture::Sh4, name.to_string(), vec![], sections);
    obj.entry = Some(entry.unwrap_or(base) as u64);
    log::debug!("Loaded SH-4 binary: {} sections at {base:#X}", obj.sections.len());
    Ok(obj)
}
