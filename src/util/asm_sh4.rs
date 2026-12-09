//! GNU as listing of an SH-4 split object.
//!
//! Instructions are written as `.2byte` with the disassembly in a comment, so the file
//! reassembles to the same bytes with `sh-elf-as -little`. GNU as can't express a BSR to
//! another object, so R_SH_IND12W sites keep their original displacement.

use std::{collections::BTreeMap, io::Write};

use anyhow::{Result, bail};

use crate::{
    obj::{ObjInfo, ObjReloc, ObjRelocKind, ObjSection, ObjSectionKind, ObjSymbol, ObjSymbolKind},
    util::sh4_dis::{disassemble, is_known},
};

pub fn write_asm_sh4<W>(w: &mut W, obj: &ObjInfo) -> Result<()>
where W: Write + ?Sized {
    writeln!(w, "/* SH-4, little-endian: sh-elf-as -little */")?;
    for (section_index, section) in obj.sections.iter() {
        let mut labels: BTreeMap<u32, Vec<&ObjSymbol>> = BTreeMap::new();
        for (_, s) in obj.symbols.for_section(section_index) {
            if s.kind != ObjSymbolKind::Section {
                labels.entry(s.address as u32).or_default().push(s);
            }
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
        if section.kind == ObjSectionKind::Bss {
            write_bss(w, section, &labels)?;
        } else {
            write_bytes(w, obj, section, &labels)?;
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

fn reloc_target(obj: &ObjInfo, reloc: &ObjReloc) -> String {
    let name = &obj.symbols[reloc.target_symbol].name;
    match reloc.addend {
        0 => name.clone(),
        a if a > 0 => format!("{name} + {a:#X}"),
        a => format!("{name} - {:#X}", -a),
    }
}

/// Inside a function, halfwords are instructions; elsewhere, data
fn in_function(labels: &BTreeMap<u32, Vec<&ObjSymbol>>, pos: u32) -> bool {
    labels.range(..=pos).next_back().is_some_and(|(&a, syms)| {
        syms.iter().any(|s| {
            s.kind == ObjSymbolKind::Function && (!s.size_known || pos < a + s.size as u32)
        })
    })
}

fn write_bytes<W>(
    w: &mut W,
    obj: &ObjInfo,
    section: &ObjSection,
    labels: &BTreeMap<u32, Vec<&ObjSymbol>>,
) -> Result<()>
where
    W: Write + ?Sized,
{
    let data = &section.data;
    let base = section.virtual_address.unwrap_or(section.address) as u32;
    let end = data.len() as u32;
    let mut pos = 0u32;
    while pos < end {
        if let Some(syms) = labels.get(&pos) {
            write_labels(w, syms)?;
        }
        let next_label = labels.range(pos + 1..).next().map(|(&a, _)| a).unwrap_or(end);
        let next_reloc = section.relocations.range(pos + 1..).next().map(|(a, _)| a).unwrap_or(end);
        let stop = next_label.min(next_reloc);
        let addr = base + pos;
        if let Some(reloc) = section.relocations.at(pos) {
            match reloc.kind {
                ObjRelocKind::Absolute => {
                    writeln!(w, "    .4byte {} /* {addr:08X} */", reloc_target(obj, reloc))?;
                    pos += 4;
                }
                ObjRelocKind::ShInd12w => {
                    let hw = u16::from_le_bytes([data[pos as usize], data[pos as usize + 1]]);
                    writeln!(
                        w,
                        "    .2byte {hw:#06X} /* {addr:08X} {} -> {} */",
                        disassemble(hw, addr),
                        reloc_target(obj, reloc)
                    )?;
                    pos += 2;
                }
                kind => bail!("Unsupported relocation {kind:?} in SH-4 asm"),
            }
            continue;
        }
        if in_function(labels, pos) && pos % 2 == 0 && pos + 2 <= stop {
            let hw = u16::from_le_bytes([data[pos as usize], data[pos as usize + 1]]);
            if is_known(hw) {
                writeln!(w, "    .2byte {hw:#06X} /* {addr:08X} {} */", disassemble(hw, addr))?;
            } else {
                writeln!(w, "    .2byte {hw:#06X} /* {addr:08X} */")?;
            }
            pos += 2;
            continue;
        }
        let run_end = stop.min(pos + 16);
        if data[pos as usize..stop as usize].iter().all(|&b| b == 0) && stop - pos > 16 {
            writeln!(w, "    .space {:#X} /* {addr:08X} */", stop - pos)?;
            pos = stop;
            continue;
        }
        let bytes: Vec<String> =
            data[pos as usize..run_end as usize].iter().map(|b| format!("{b:#04X}")).collect();
        writeln!(w, "    .byte {} /* {addr:08X} */", bytes.join(", "))?;
        pos = run_end;
    }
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
        if let Some(syms) = labels.get(&pos) {
            write_labels(w, syms)?;
        }
    }
    Ok(())
}
