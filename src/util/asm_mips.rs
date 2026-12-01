use std::{
    collections::{BTreeMap, BTreeSet},
    io::Write,
};

use address_space::Vram;
use anyhow::{Result, bail};
use rabbitizer::{
    Instruction, InstructionDisplayFlags, InstructionFlags, IsaExtension, opcodes::Opcode,
};

use crate::obj::{
    ObjInfo, ObjReloc, ObjRelocKind, ObjSection, ObjSectionKind, ObjSymbol, ObjSymbolKind,
};

pub fn write_asm_mips<W>(w: &mut W, obj: &ObjInfo) -> Result<()>
where W: Write + ?Sized {
    writeln!(w, ".set noat")?;
    writeln!(w, ".set noreorder")?;
    writeln!(w, ".set gp=64")?;
    for (section_index, section) in obj.sections.iter() {
        let mut symbols: Vec<&ObjSymbol> = obj
            .symbols
            .for_section(section_index)
            .map(|(_, s)| s)
            .filter(|s| s.kind != ObjSymbolKind::Section)
            .collect();
        symbols.sort_by_key(|s| s.address);
        let mut labels: BTreeMap<u32, Vec<&ObjSymbol>> = BTreeMap::new();
        for s in symbols {
            labels.entry(s.address as u32).or_default().push(s);
        }
        writeln!(w)?;
        let flags = match section.kind {
            ObjSectionKind::Code => "\"ax\", @progbits",
            ObjSectionKind::Data => "\"wa\", @progbits",
            ObjSectionKind::ReadOnlyData => "\"a\", @progbits",
            ObjSectionKind::Bss => "\"wa\", @nobits",
        };
        writeln!(w, ".section {}, {}", section.name, flags)?;
        if section.align > 1 {
            writeln!(w, ".balign {}", section.align)?;
        }
        match section.kind {
            ObjSectionKind::Code => write_code(w, obj, section, &labels)?,
            ObjSectionKind::Data | ObjSectionKind::ReadOnlyData => {
                write_data(w, obj, section, &labels)?
            }
            ObjSectionKind::Bss => write_bss(w, section, &labels)?,
        }
    }
    Ok(())
}

fn write_labels<W>(w: &mut W, labels: &[&ObjSymbol]) -> Result<()>
where W: Write + ?Sized {
    for s in labels {
        if s.flags.is_global() || s.flags.is_weak() {
            writeln!(w, "{} {}", if s.flags.is_weak() { ".weak" } else { ".global" }, s.name)?;
        }
        match s.kind {
            ObjSymbolKind::Function => writeln!(w, ".type {}, @function", s.name)?,
            ObjSymbolKind::Object => writeln!(w, ".type {}, @object", s.name)?,
            _ => {}
        }
        writeln!(w, "{}:", s.name)?;
    }
    Ok(())
}

fn write_size_ends<W>(w: &mut W, labels: &BTreeMap<u32, Vec<&ObjSymbol>>, at: u32) -> Result<()>
where W: Write + ?Sized {
    for syms in labels.range(..at).map(|(_, v)| v) {
        for s in syms {
            if s.size_known && s.size > 0 && (s.address + s.size) as u32 == at {
                writeln!(w, ".size {}, . - {}", s.name, s.name)?;
            }
        }
    }
    Ok(())
}

fn reloc_target(obj: &ObjInfo, reloc: &ObjReloc) -> String {
    let name = &obj.symbols[reloc.target_symbol].name;
    match reloc.addend {
        0 => name.clone(),
        a if a > 0 => format!("{name} + {a:#X}"),
        a => format!("{name} - {:#X}", -a),
    }
}

fn write_code<W>(
    w: &mut W,
    obj: &ObjInfo,
    section: &ObjSection,
    labels: &BTreeMap<u32, Vec<&ObjSymbol>>,
) -> Result<()>
where
    W: Write + ?Sized,
{
    let flags = InstructionFlags::new_extension(IsaExtension::R5900EE);
    let display_flags = InstructionDisplayFlags::new_gnu_as().with_named_fpr(false);
    let base = section.virtual_address.unwrap_or(section.address) as u32;
    let words: Vec<u32> =
        section.data.chunks_exact(4).map(|c| u32::from_le_bytes(c.try_into().unwrap())).collect();
    if section.data.len() % 4 != 0 {
        bail!("{} size {:#X} is not a multiple of 4", section.name, section.data.len());
    }
    let instrs: Vec<Instruction> = words
        .iter()
        .enumerate()
        .map(|(i, &word)| Instruction::new(word, Vram::new(base + 4 * i as u32), flags))
        .collect();

    let mut branch_labels = BTreeSet::new();
    for (i, ins) in instrs.iter().enumerate() {
        let offset = 4 * i as u32;
        if section.relocations.at(offset).is_some() {
            continue;
        }
        if let Some(target) = ins.get_branch_vram_generic() {
            let target = target.inner().wrapping_sub(base);
            if (target as usize) < section.data.len() {
                branch_labels.insert(target);
            }
        }
    }

    for (i, ins) in instrs.iter().enumerate() {
        let offset = 4 * i as u32;
        write_size_ends(w, labels, offset)?;
        if let Some(syms) = labels.get(&offset) {
            write_labels(w, syms)?;
        }
        if branch_labels.contains(&offset) {
            writeln!(w, ".L{:08X}:", base + offset)?;
        }
        write!(w, "    /* {:08X} {:08X} */  ", base + offset, ins.word())?;
        let reloc = section.relocations.at(offset);
        let imm = match reloc {
            Some(reloc) => Some(match reloc.kind {
                ObjRelocKind::MipsHi16 => format!("%hi({})", reloc_target(obj, reloc)),
                ObjRelocKind::MipsLo16 => format!("%lo({})", reloc_target(obj, reloc)),
                ObjRelocKind::MipsGpRel16 | ObjRelocKind::MipsLiteral => {
                    format!("%gp_rel({})", reloc_target(obj, reloc))
                }
                ObjRelocKind::Mips26 => reloc_target(obj, reloc),
                ObjRelocKind::Absolute => {
                    writeln!(w, ".word {}", reloc_target(obj, reloc))?;
                    continue;
                }
                kind => bail!("Unsupported relocation {kind:?} in MIPS code"),
            }),
            None => ins.get_branch_vram_generic().and_then(|target| {
                let target = target.inner().wrapping_sub(base);
                branch_labels.contains(&target).then(|| format!(".L{:08X}", base + target))
            }),
        };
        if !ins.is_valid() || ins.opcode() == Opcode::ALL_INVALID {
            writeln!(w, ".word {:#010X}", ins.word())?;
            continue;
        }
        writeln!(w, "{}", ins.display(&display_flags, imm.as_deref(), 0))?;
    }
    write_size_ends(w, labels, section.data.len() as u32)?;
    Ok(())
}

fn write_data<W>(
    w: &mut W,
    obj: &ObjInfo,
    section: &ObjSection,
    labels: &BTreeMap<u32, Vec<&ObjSymbol>>,
) -> Result<()>
where
    W: Write + ?Sized,
{
    let data = &section.data;
    let mut pos = 0u32;
    let end = data.len() as u32;
    while pos < end {
        write_size_ends(w, labels, pos)?;
        if let Some(syms) = labels.get(&pos) {
            write_labels(w, syms)?;
        }
        let next_label = labels.range(pos + 1..).next().map(|(&a, _)| a).unwrap_or(end);
        if let Some(reloc) = section.relocations.at(pos) {
            if reloc.kind != ObjRelocKind::Absolute {
                bail!("Unsupported relocation {:?} in MIPS data", reloc.kind);
            }
            writeln!(w, "    .word {}", reloc_target(obj, reloc))?;
            pos += 4;
        } else if pos % 4 == 0 && pos + 4 <= next_label {
            let word = u32::from_le_bytes(data[pos as usize..pos as usize + 4].try_into().unwrap());
            writeln!(w, "    .word {word:#010X}")?;
            pos += 4;
        } else {
            writeln!(w, "    .byte {:#04X}", data[pos as usize])?;
            pos += 1;
        }
    }
    write_size_ends(w, labels, end)?;
    Ok(())
}

fn write_bss<W>(
    w: &mut W,
    section: &ObjSection,
    labels: &BTreeMap<u32, Vec<&ObjSymbol>>,
) -> Result<()>
where
    W: Write + ?Sized,
{
    let end = section.size as u32;
    let mut pos = 0u32;
    let mut points: Vec<u32> = labels.keys().copied().filter(|&a| a < end).collect();
    points.push(end);
    for next in points {
        if next > pos {
            writeln!(w, "    .space {:#X}", next - pos)?;
            pos = next;
        }
        write_size_ends(w, labels, pos)?;
        if let Some(syms) = labels.get(&pos) {
            write_labels(w, syms)?;
        }
    }
    Ok(())
}
