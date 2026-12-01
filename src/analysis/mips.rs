use std::{cmp::min, collections::BTreeMap};

use address_space::{AddressRange, GpValue, Rom, RomVramRange, Size, UserSize, Vram};
use anyhow::{Context as _, Result, anyhow, bail, ensure};
use rabbitizer::{Instruction, InstructionFlags, IsaExtension};
use spimdisasm::{
    analysis::StringGuesserFlags,
    config::{Compiler, Endian, GlobalConfigBuilder, GpConfig},
    context::{ContextBuilder, GlobalSegmentBuilder, builder::AbsoluteSegmentBuilder},
    metadata::SymbolType,
    relocation::{RelocReferencedSym, RelocationInfo, RelocationType, UserRelocs},
    sections::before_proc::{
        DataSection, DataSectionSettings, ExecutableSection, ExecutableSectionSettings,
        NobitsSection, NobitsSectionSettings,
    },
    segments::ParentSegmentInfo,
    str_decoding::Encoding,
    symbols::{RomSymbolProcessed, Symbol},
};

use crate::{
    analysis::cfa::SectionAddress,
    obj::{
        ObjArchitecture, ObjInfo, ObjKind, ObjReloc, ObjRelocKind, ObjSection, ObjSectionKind,
        ObjSymbol, ObjSymbolKind, SectionIndex, SymbolIndex,
    },
    util::{
        config::{create_auto_symbol_name, is_generated_data_name},
        mips_elf::is_opaque_section,
        split::is_linker_generated_label,
    },
};

struct FoundReloc {
    address: u32,
    kind: ObjRelocKind,
    target: u32,
}

pub fn analyze_mips(obj: &mut ObjInfo, encoding: Option<&str>) -> Result<()> {
    ensure!(obj.architecture == ObjArchitecture::Mips, "not a MIPS object");
    ensure!(obj.kind == ObjKind::Executable, "MIPS analysis expects an executable");

    let (functions, data_symbols, relocs) = run_spimdisasm(obj, encoding)?;
    log::debug!(
        "spimdisasm: {} functions, {} data symbols, {} relocations",
        functions.len(),
        data_symbols.len(),
        relocs.len()
    );

    for &(address, size) in &functions {
        let (section_index, section) = obj.sections.at_address(address)?;
        // ELF sizes win
        if obj
            .symbols
            .for_section_range(section_index, ..address)
            .rev()
            .find(|(_, s)| s.kind == ObjSymbolKind::Function && s.size_known)
            .is_some_and(|(_, s)| address < (s.address + s.size) as u32)
        {
            log::debug!("spimdisasm function {address:#010X} is inside a known function");
            continue;
        }
        let size = trim_padding(section, address, size);
        obj.add_symbol(
            ObjSymbol {
                name: create_auto_symbol_name("fn", obj.module_id, address),
                address: address as u64,
                section: Some(section_index),
                size: size as u64,
                size_known: true,
                kind: ObjSymbolKind::Function,
                align: Some(min(16, 1 << address.trailing_zeros())),
                ..Default::default()
            },
            false,
        )?;
    }

    for &address in &data_symbols {
        let (section_index, section) = obj.sections.at_address(address)?;
        let split_start = section
            .splits
            .for_address(address)
            .map(|(start, _)| start)
            .unwrap_or(section.address as u32);
        if obj
            .symbols
            .for_section_range(section_index, split_start..=address)
            .any(|(_, s)| s.kind != ObjSymbolKind::Section)
        {
            continue;
        }
        obj.symbols.add_direct(ObjSymbol {
            name: create_auto_symbol_name("lbl", obj.module_id, address),
            address: address as u64,
            section: Some(section_index),
            kind: ObjSymbolKind::Object,
            ..Default::default()
        })?;
    }

    let mut split_starts = Vec::new();
    for (section_index, section) in obj.sections.iter() {
        if section.kind == ObjSectionKind::Code {
            continue;
        }
        for (start, _) in section.splits.iter() {
            let has_symbol = obj
                .symbols
                .at_section_address(section_index, start)
                .any(|(_, s)| s.kind != ObjSymbolKind::Section);
            if !has_symbol {
                split_starts.push((section_index, start));
            }
        }
    }
    for (section_index, start) in split_starts {
        obj.symbols.add_direct(ObjSymbol {
            name: create_auto_symbol_name("lbl", obj.module_id, start),
            address: start as u64,
            section: Some(section_index),
            kind: ObjSymbolKind::Object,
            ..Default::default()
        })?;
    }

    infer_data_sizes(obj)?;

    for reloc in relocs {
        apply_reloc(obj, reloc)?;
    }
    infer_data_sizes(obj)?;
    Ok(())
}

type SpimResult = (Vec<(u32, u32)>, Vec<u32>, Vec<FoundReloc>);

fn run_spimdisasm(obj: &ObjInfo, encoding: Option<&str>) -> Result<SpimResult> {
    let compiler = Some(if obj.mips_gcc { Compiler::EEGCC } else { Compiler::MWCCPS2 });
    let isa = InstructionFlags::new_extension(IsaExtension::R5900EE);
    let global_config = GlobalConfigBuilder::new(Endian::Little)
        .with_gp_config(obj.sda_base.map(|gp| GpConfig::new_sdata(GpValue::new(gp))))
        .build();
    let text_settings = ExecutableSectionSettings::new(compiler, isa);
    let data_settings = DataSectionSettings::new(compiler);
    // for pointers to unnamed literals
    let rodata_settings = if obj.sda_base.is_some() {
        let flags = StringGuesserFlags::Basic
            | StringGuesserFlags::MultipleReferences
            | StringGuesserFlags::UnreferencedStrings
            | StringGuesserFlags::UnreferencedButSymbolized
            | StringGuesserFlags::UnreferencedAfterZeroPadding;
        DataSectionSettings::new(compiler)
            .with_string_guesser_flags(flags)
            .with_encoding(string_encoding(encoding)?)
    } else {
        DataSectionSettings::new(compiler)
    };
    let bss_settings = NobitsSectionSettings::new(compiler);

    let mut sections =
        obj.sections.iter().filter(|(_, s)| !is_opaque_section(&s.name)).collect::<Vec<_>>();
    sections.sort_by_key(|(_, s)| s.address);
    let first = sections.first().ok_or_else(|| anyhow!("no sections"))?.1;
    let last_loaded = sections
        .iter()
        .rev()
        .find(|(_, s)| s.kind != ObjSectionKind::Bss)
        .ok_or_else(|| anyhow!("no loaded sections"))?
        .1;
    let vram_end = sections.iter().map(|(_, s)| s.address + s.size).max().unwrap() as u32;
    let rom_start = first.file_offset as u32;
    let rom_end = (last_loaded.file_offset + last_loaded.size) as u32;
    let vram_start = first.address as u32;
    let ranges = RomVramRange::new(
        AddressRange::new(Rom::new(rom_start), Rom::new(rom_end))
            .ok_or_else(|| anyhow!("bad rom range"))?,
        AddressRange::new(Vram::new(vram_start), Vram::new(vram_end))
            .ok_or_else(|| anyhow!("bad vram range"))?,
        4,
    )
    .ok_or_else(|| anyhow!("bad segment ranges"))?;
    let rom_of = |section_index: SectionIndex, address: u32| -> Option<Rom> {
        let s = &obj.sections[section_index];
        (s.kind != ObjSectionKind::Bss)
            .then(|| Rom::new((s.file_offset + (address as u64 - s.address)) as u32))
    };

    let mut segment = GlobalSegmentBuilder::new(obj.name.as_str(), ranges);
    for (_, symbol) in obj.symbols.iter() {
        let Some(section_index) = symbol.section else { continue };
        let address = symbol.address as u32;
        let typ = match symbol.kind {
            ObjSymbolKind::Function => Some(SymbolType::Function),
            _ => None,
        };
        let size = if symbol.size_known && symbol.kind != ObjSymbolKind::Function {
            UserSize::new_checked(symbol.size as u32)
        } else {
            None
        };
        if let Err(e) = segment.add_user_symbol(
            symbol.name.as_str(),
            Vram::new(address),
            rom_of(section_index, address),
            size,
            typ,
        ) {
            log::debug!("spimdisasm: skipping symbol {} ({:?})", symbol.name, e);
        }
    }
    let mut heater = segment.finish_symbols();
    for (_, s) in &sections {
        let rom = Rom::new(s.file_offset as u32);
        let vram = Vram::new(s.address as u32);
        match s.kind {
            ObjSectionKind::Code => heater
                .preheat_text(&global_config, &text_settings, s.name.as_str(), &s.data, rom, vram)
                .map_err(|e| anyhow!("preheat {}: {:?}", s.name, e))?,
            ObjSectionKind::Data => heater
                .preheat_data(&global_config, &data_settings, s.name.as_str(), &s.data, rom, vram)
                .map_err(|e| anyhow!("preheat {}: {:?}", s.name, e))?,
            ObjSectionKind::ReadOnlyData => heater
                .preheat_rodata(&global_config, &data_settings, s.name.as_str(), &s.data, rom, vram)
                .map_err(|e| anyhow!("preheat {}: {:?}", s.name, e))?,
            ObjSectionKind::Bss => {}
        }
    }
    let mut builder = ContextBuilder::new();
    builder.add_global_segment(heater).map_err(|e| anyhow!("spimdisasm segment: {:?}", e))?;
    let mut context = builder
        .build(global_config, AbsoluteSegmentBuilder::new())
        .map_err(|e| anyhow!("spimdisasm context: {:?}", e))?;

    let parent = ParentSegmentInfo::new(Rom::new(rom_start), Vram::new(vram_start), None);
    let user_relocs = UserRelocs::new();
    let mut functions = Vec::new();
    let mut data_symbols = Vec::new();
    let mut relocs = Vec::new();
    let collect = |start: u32, list: &[Option<RelocationInfo>], relocs: &mut Vec<FoundReloc>| {
        for (i, r) in list.iter().enumerate() {
            let Some(r) = r else { continue };
            if let Some(found) = convert_reloc(start + 4 * i as u32, r) {
                relocs.push(found);
            }
        }
    };
    // .data needs .rodata's guessed strings
    enum Created {
        Text(ExecutableSection),
        Data(DataSection),
        Bss(NobitsSection),
    }
    let mut created = Vec::with_capacity(sections.len());
    for (_, s) in &sections {
        let rom = Rom::new(s.file_offset as u32);
        let vram = Vram::new(s.address as u32);
        let name = s.name.as_str();
        created.push(match s.kind {
            ObjSectionKind::Code => Created::Text(
                context
                    .create_section_text(
                        &text_settings,
                        name,
                        s.data.clone(),
                        rom,
                        vram,
                        parent.clone(),
                    )
                    .map_err(|e| anyhow!("text {}: {:?}", s.name, e))?,
            ),
            ObjSectionKind::Data => Created::Data(
                context
                    .create_section_data(
                        &data_settings,
                        name,
                        s.data.clone(),
                        rom,
                        vram,
                        parent.clone(),
                    )
                    .map_err(|e| anyhow!("data {}: {:?}", s.name, e))?,
            ),
            ObjSectionKind::ReadOnlyData => Created::Data(
                context
                    .create_section_rodata(
                        &rodata_settings,
                        name,
                        s.data.clone(),
                        rom,
                        vram,
                        parent.clone(),
                    )
                    .map_err(|e| anyhow!("rodata {}: {:?}", s.name, e))?,
            ),
            ObjSectionKind::Bss => {
                let start = Vram::new(s.address as u32);
                let range = AddressRange::new(start, start + Size::new(s.size as u32))
                    .ok_or_else(|| anyhow!("bad bss range"))?;
                Created::Bss(
                    context
                        .create_section_bss(&bss_settings, name, range, parent.clone())
                        .map_err(|e| anyhow!("bss {}: {:?}", s.name, e))?,
                )
            }
        });
    }
    for section in created {
        match section {
            Created::Text(section) => {
                let section = section
                    .post_process(&mut context, &user_relocs)
                    .map_err(|e| anyhow!("text post-process: {:?}", e))?;
                for sym in section.symbols() {
                    let r = sym.vram_range();
                    let start = r.start().inner();
                    functions.push((start, r.size().inner()));
                    collect(start, sym.relocs(), &mut relocs);
                }
            }
            Created::Data(section) => {
                let section = section
                    .post_process(&mut context, &user_relocs)
                    .map_err(|e| anyhow!("data post-process: {:?}", e))?;
                for sym in section.data_symbols() {
                    let start = sym.vram_range().start().inner();
                    data_symbols.push(start);
                    collect(start, sym.relocs(), &mut relocs);
                }
            }
            Created::Bss(section) => {
                let section = section
                    .post_process(&mut context)
                    .map_err(|e| anyhow!("bss post-process: {:?}", e))?;
                for sym in section.nobits_symbols() {
                    data_symbols.push(sym.vram_range().start().inner());
                }
            }
        }
    }
    Ok((functions, data_symbols, relocs))
}

fn string_encoding(name: Option<&str>) -> Result<Encoding> {
    Ok(match name.map(str::to_ascii_lowercase).as_deref() {
        None | Some("ascii") => Encoding::Ascii,
        Some("shiftjis" | "shift-jis" | "sjis") => Encoding::ShiftJis,
        Some("eucjp" | "euc-jp") => Encoding::EucJp,
        Some("euccn" | "euc-cn") => Encoding::EucCn,
        Some(other) => bail!("unknown string_encoding {other:?}"),
    })
}

fn convert_reloc(address: u32, r: &RelocationInfo) -> Option<FoundReloc> {
    let kind = match r.reloc_type() {
        RelocationType::R_MIPS_HI16 => ObjRelocKind::MipsHi16,
        RelocationType::R_MIPS_LO16 => ObjRelocKind::MipsLo16,
        RelocationType::R_MIPS_26 => ObjRelocKind::Mips26,
        RelocationType::R_MIPS_32 => ObjRelocKind::Absolute,
        // MipsLiteral: see apply_reloc
        RelocationType::R_MIPS_GPREL16 | RelocationType::R_MIPS_LITERAL => {
            ObjRelocKind::MipsGpRel16
        }
        _ => return None,
    };
    let target = match r.referenced_sym() {
        RelocReferencedSym::Address { addended_vram, .. } => addended_vram.inner(),
        RelocReferencedSym::Label(vram) => vram.inner(),
        _ => return None,
    };
    Some(FoundReloc { address, kind, target })
}

fn infer_data_sizes(obj: &mut ObjInfo) -> Result<()> {
    let mut updates = Vec::new();
    for (section_index, section) in obj.sections.iter() {
        if section.kind == ObjSectionKind::Code {
            continue;
        }
        let end = (section.address + section.size) as u32;
        let mut by_address: BTreeMap<u32, SymbolIndex> = BTreeMap::new();
        for (idx, symbol) in obj.symbols.for_section(section_index) {
            by_address.entry(symbol.address as u32).or_insert(idx);
        }
        let addrs: Vec<u32> = by_address.keys().copied().collect();
        for (i, &addr) in addrs.iter().enumerate() {
            let mut next = addrs.get(i + 1).copied().unwrap_or(end);
            if let Some((_, split)) = section.splits.for_address(addr) {
                next = next.min(split.end.max(addr));
            }
            let size_end = data_end(section, addr, next);
            for (idx, symbol) in obj.symbols.at_section_address(section_index, addr) {
                if symbol.size == 0
                    && symbol.kind != ObjSymbolKind::Section
                    && !is_linker_generated_label(&symbol.name)
                {
                    updates.push((idx, (size_end - addr) as u64));
                }
            }
        }
    }
    for (idx, size) in updates {
        let mut symbol = obj.symbols[idx].clone();
        symbol.size = size;
        symbol.size_known = true;
        if symbol.align.is_none() && symbol.section.is_some() {
            symbol.align = Some(min(16, 1 << (symbol.address as u32).trailing_zeros()));
        }
        obj.symbols.replace(idx, symbol)?;
    }
    Ok(())
}

fn apply_reloc(obj: &mut ObjInfo, found: FoundReloc) -> Result<()> {
    let (source_section, _) = obj
        .sections
        .at_address(found.address)
        .with_context(|| format!("relocation source {:#010X}", found.address))?;
    if obj.blocked_relocation_sources.contains(SectionAddress::new(source_section, found.address))
        || obj.sections.at_address(found.target).is_ok_and(|(target_section, _)| {
            obj.blocked_relocation_targets
                .contains(SectionAddress::new(target_section, found.target))
        })
    {
        return Ok(());
    }
    if found.kind == ObjRelocKind::Absolute
        && let Ok((target_section, section)) = obj.sections.at_address(found.target)
        && section.kind == ObjSectionKind::Code
        && !obj
            .symbols
            .for_section_range(target_section, ..=found.target)
            .rev()
            .find(|(_, s)| s.kind == ObjSymbolKind::Function && s.size_known)
            .is_some_and(|(_, s)| found.target < (s.address + s.size) as u32)
    {
        log::debug!(
            "Ignoring data word {:#010X} -> {:#010X}: not inside a function",
            found.address,
            found.target
        );
        return Ok(());
    }
    // False pointers break the link; missed ones don't
    let max_bss_field_offset: u32 = if obj.sda_base.is_some() { 0x100 } else { 0x10000 };
    if found.kind == ObjRelocKind::Absolute
        && let Ok((target_section, section)) = obj.sections.at_address(found.target)
        && section.kind == ObjSectionKind::Bss
        && !obj
            .symbols
            .for_section_range(target_section, ..=found.target)
            .rev()
            .find(|(_, s)| s.kind != ObjSymbolKind::Section)
            .is_some_and(|(_, s)| found.target - s.address as u32 <= max_bss_field_offset)
    {
        log::debug!(
            "Ignoring data word {:#010X} -> {:#010X}: too far into a .bss object",
            found.address,
            found.target
        );
        return Ok(());
    }
    // e.g. mask 0x00FFFFFF
    const MAX_BSS_CODE_OFFSET: u32 = 0x10000;
    if obj.sda_base.is_some()
        && matches!(found.kind, ObjRelocKind::MipsHi16 | ObjRelocKind::MipsLo16)
        && let Ok((target_section, section)) = obj.sections.at_address(found.target)
        && section.kind == ObjSectionKind::Bss
        && !obj
            .symbols
            .for_section_range(target_section, ..=found.target)
            .rev()
            .find(|(_, s)| s.kind != ObjSymbolKind::Section)
            .is_some_and(|(_, s)| found.target - s.address as u32 <= MAX_BSS_CODE_OFFSET)
    {
        log::debug!(
            "Ignoring %hi/%lo {:#010X} -> {:#010X}: too far into a .bss object",
            found.address,
            found.target
        );
        return Ok(());
    }
    let (target_symbol, addend) = match obj.sections.at_address(found.target) {
        Ok((target_section, _)) => {
            let target = SectionAddress::new(target_section, found.target);
            // %hi/%lo into small data is asm (_fbss)
            let small_data = matches!(
                obj.sections[target_section].name.as_str(),
                ".sdata" | ".sbss" | ".lit4" | ".lit8"
            );
            let linker_label = (obj.sda_base.is_some()
                && small_data
                && matches!(found.kind, ObjRelocKind::MipsHi16 | ObjRelocKind::MipsLo16))
            .then(|| {
                obj.symbols
                    .at_section_address(target_section, found.target)
                    .find(|(_, s)| is_linker_generated_label(&s.name))
                    .map(|(idx, _)| idx)
            })
            .flatten();
            if let Some(idx) = linker_label {
                (idx, 0)
            } else if let Some((idx, symbol)) = obj.symbols.for_relocation(target, found.kind)? {
                (idx, found.target as i64 - symbol.address as i64)
            } else if let Some((idx, _)) = obj
                .symbols
                .at_section_address(target_section, found.target)
                .find(|(_, s)| s.kind != ObjSymbolKind::Section)
            {
                (idx, 0)
            } else {
                let is_code = obj.sections[target_section].kind == ObjSectionKind::Code;
                let idx = obj.symbols.add_direct(ObjSymbol {
                    name: create_auto_symbol_name("lbl", obj.module_id, found.target),
                    address: found.target as u64,
                    section: Some(target_section),
                    // else padding overlaps
                    kind: if is_code { ObjSymbolKind::Unknown } else { ObjSymbolKind::Object },
                    ..Default::default()
                })?;
                (idx, 0)
            }
        }
        // unnamed: a constant
        Err(_) if obj.sda_base.is_some() => match obj
            .symbols
            .iter_abs()
            .find(|(_, s)| s.address as u32 == found.target && !is_generated_data_name(&s.name))
        {
            Some((idx, _)) => (idx, 0),
            None => return Ok(()),
        },
        Err(_) => (abs_symbol(obj, found.target, found.kind)?, 0),
    };
    let kind = match obj.sections.at_address(found.target) {
        Ok((_, s)) if found.kind == ObjRelocKind::MipsGpRel16 && s.name.starts_with(".lit") => {
            ObjRelocKind::MipsLiteral
        }
        _ => found.kind,
    };
    let reloc = ObjReloc { kind, target_symbol, addend, module: None };
    let section = &mut obj.sections[source_section];
    if let Err(e) = section.relocations.insert(found.address, reloc) {
        bail!("Conflicting relocations at {:#010X}: {:?}", found.address, e.value);
    }
    Ok(())
}

fn abs_symbol(obj: &mut ObjInfo, address: u32, kind: ObjRelocKind) -> Result<SymbolIndex> {
    if let Some((idx, _)) =
        obj.symbols.iter_abs().find(|(_, symbol)| symbol.address as u32 == address)
    {
        return Ok(idx);
    }
    let prefix = if kind == ObjRelocKind::Mips26 { "fn" } else { "lbl" };
    obj.symbols.add_direct(ObjSymbol {
        name: create_auto_symbol_name(prefix, obj.module_id, address),
        address: address as u64,
        section: None,
        kind: if kind == ObjRelocKind::Mips26 {
            ObjSymbolKind::Function
        } else {
            ObjSymbolKind::Unknown
        },
        ..Default::default()
    })
}

fn trim_padding(section: &ObjSection, address: u32, size: u32) -> u32 {
    let flags = InstructionFlags::new_extension(IsaExtension::R5900EE);
    let word = |addr: u32| -> Option<u32> {
        let off = (addr as u64).checked_sub(section.address)? as usize;
        section.data.get(off..off + 4).map(|b| u32::from_le_bytes(b.try_into().unwrap()))
    };
    let mut size = size;
    let mut trimmed = 0;
    while size >= 8 && trimmed < 12 {
        let end = address + size;
        if word(end - 4) != Some(0) {
            break;
        }
        let Some(prev) = word(end - 8) else { break };
        if Instruction::new(prev, Vram::new(end - 8), flags).opcode().has_delay_slot() {
            break;
        }
        size -= 4;
        trimmed += 4;
    }
    size
}

fn data_end(section: &ObjSection, addr: u32, next: u32) -> u32 {
    if section.kind == ObjSectionKind::Bss || next <= addr {
        return next;
    }
    let align = min(16, 1u32 << next.trailing_zeros());
    let lowest = (next + 1).saturating_sub(align).max(addr + 1);
    let step = if addr % 4 == 0 { 4 } else { 1 };
    let byte = |a: u32| section.data.get((a as u64 - section.address) as usize).copied();
    let mut end = next;
    while end >= lowest + step && end - step > addr {
        if (end - step..end).all(|a| byte(a) == Some(0)) {
            end -= step;
        } else {
            break;
        }
    }
    end
}
