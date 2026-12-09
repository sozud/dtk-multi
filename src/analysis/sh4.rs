//! SH-4 analysis for SHC-built Dreamcast binaries.
//!
//! Traces code from the entry point, configured symbols and pointers, then adds:
//! - a function symbol at every traced root (entry, symbols, BSR targets, pool and data words
//!   that point at plausible code);
//! - R_SH_DIR32 relocations on literal pool words and on data words that point at functions;
//! - R_SH_IND12W relocations on BSR, and on BRA to another function (tail calls).
//!
//! False pointers only cost shiftability, not matching: every relocation reproduces the bytes.

use std::collections::{BTreeMap, BTreeSet};

use anyhow::{Result, ensure};

use crate::{
    analysis::cfa::SectionAddress,
    obj::{
        ObjArchitecture, ObjInfo, ObjKind, ObjReloc, ObjRelocKind, ObjSectionKind, ObjSymbol,
        ObjSymbolKind, SectionIndex, SymbolIndex,
    },
    util::{config::create_auto_symbol_name, sh4_dis::is_known},
};

/// Read-only view of the binary by address
struct Image {
    ranges: Vec<(u32, u32, SectionIndex, bool)>,
    data: Vec<Vec<u8>>,
}

impl Image {
    fn new(obj: &ObjInfo) -> Self {
        let mut ranges = Vec::new();
        let mut data = Vec::new();
        for (index, section) in obj.sections.iter() {
            if section.kind == ObjSectionKind::Bss {
                continue;
            }
            let start = section.address as u32;
            ranges.push((
                start,
                start + section.size as u32,
                index,
                section.kind == ObjSectionKind::Code,
            ));
            data.push(section.data.clone());
        }
        Self { ranges, data }
    }

    fn find(&self, addr: u32) -> Option<usize> {
        self.ranges.iter().position(|&(s, e, _, _)| s <= addr && addr < e)
    }

    fn is_code(&self, addr: u32) -> bool { self.find(addr).is_some_and(|i| self.ranges[i].3) }

    fn bytes<const N: usize>(&self, addr: u32) -> Option<[u8; N]> {
        let i = self.find(addr)?;
        let off = (addr - self.ranges[i].0) as usize;
        self.data[i].get(off..off + N).map(|b| b.try_into().unwrap())
    }

    fn hw(&self, addr: u32) -> Option<u16> { self.bytes::<2>(addr).map(u16::from_le_bytes) }

    fn word(&self, addr: u32) -> Option<u32> { self.bytes::<4>(addr).map(u32::from_le_bytes) }

    /// A plausible function start: even, in code, and the first instructions decode
    fn plausible_code(&self, addr: u32) -> bool {
        addr & 1 == 0
            && self.is_code(addr)
            && (0..4).all(|k| self.hw(addr + 2 * k).is_some_and(|hw| is_known(hw) && hw != 0))
    }
}

#[derive(Default)]
struct Trace {
    /// Traced instruction addresses
    code: BTreeSet<u32>,
    /// Function roots that traced
    functions: BTreeSet<u32>,
    /// MOV.L @(disp,PC) pool words
    pool_words: BTreeSet<u32>,
    /// MOV.W @(disp,PC) pool halfwords, MOVA targets and switch tables
    pool_data: BTreeSet<u32>,
    /// (instruction, target) of BSR and BRA
    branches: Vec<(u32, u32, bool)>,
    /// Switch tables: (table, entry count)
    tables: Vec<(u32, u32)>,
}

fn disp12(hw: u16) -> i64 { ((((hw & 0xFFF) as i32) << 20) >> 20) as i64 * 2 }

fn disp8(hw: u16) -> i64 { (hw & 0xFF) as i8 as i64 * 2 }

fn target(pc: u32, disp: i64) -> u32 { (pc as i64 + 4 + disp) as u32 }

/// SHC switch: MOV #n,Rm; CMP/HS Rm,R0; BT default; SHLL R0; MOV R0,R1; MOVA table,R0;
/// MOV.W @(R0,R1),R0; BRAF R0. Entries are halfwords relative to the BRAF + 4.
fn switch_table(image: &Image, braf: u32) -> Option<(u32, u32)> {
    let mut table = None;
    let mut count = None;
    let mut bound_reg = None;
    for k in 1..=12u32 {
        let pc = braf.checked_sub(2 * k)?;
        let hw = image.hw(pc)?;
        if table.is_none() && hw >> 8 == 0xC7 {
            table = Some((pc & !3) + 4 + (hw & 0xFF) as u32 * 4);
        }
        // CMP/HS Rm,Rn (3nm2) or CMP/HI Rm,Rn (3nm6) against the bound
        if count.is_none() && bound_reg.is_none() && hw >> 12 == 3 && matches!(hw & 0xF, 2 | 6) {
            bound_reg = Some(((hw >> 4) & 0xF, hw & 0xF == 6));
        } else if let Some((reg, hi)) = bound_reg
            && count.is_none()
            && hw >> 12 == 0xE
            && (hw >> 8) & 0xF == reg
        {
            let n = (hw & 0xFF) as i8 as i32 + hi as i32;
            if n > 0 {
                count = Some(n as u32);
            }
        }
    }
    let table = table?;
    // No bound: entries run until the first case body
    let count = count.unwrap_or_else(|| {
        let mut n = 0;
        let mut lowest = u32::MAX;
        while table + 2 * n < lowest && n < 512 {
            let Some(e) = image.hw(table + 2 * n) else { break };
            let t = (braf as i64 + 4 + e as i16 as i64) as u32;
            if t & 1 != 0 || !image.is_code(t) || t <= braf {
                break;
            }
            lowest = lowest.min(t);
            n += 1;
        }
        n
    });
    (count > 0 && count <= 512).then_some((table, count))
}

fn trace_function(image: &Image, root: u32, trace: &mut Trace, roots: &mut Vec<u32>) {
    let mut stack = vec![root];
    while let Some(start) = stack.pop() {
        let mut pc = start;
        // run straight-line until a path ends
        loop {
            if trace.code.contains(&pc) || trace.pool_words.contains(&(pc & !3)) {
                break;
            }
            let Some(hw) = image.hw(pc) else { break };
            if !image.is_code(pc) || !is_known(hw) {
                break;
            }
            trace.code.insert(pc);
            let delay = |trace: &mut Trace| {
                trace.code.insert(pc + 2);
            };
            match hw >> 12 {
                0xA => {
                    let t = target(pc, disp12(hw));
                    trace.branches.push((pc, t, false));
                    delay(trace);
                    stack.push(t);
                    break;
                }
                0xB => {
                    let t = target(pc, disp12(hw));
                    trace.branches.push((pc, t, true));
                    roots.push(t);
                    delay(trace);
                    pc += 4;
                    continue;
                }
                0xD => {
                    trace.pool_words.insert((pc & !3) + 4 + (hw & 0xFF) as u32 * 4);
                }
                0x9 => {
                    trace.pool_data.insert(pc + 4 + (hw & 0xFF) as u32 * 2);
                }
                _ => {}
            }
            match hw >> 8 {
                0x89 | 0x8B => stack.push(target(pc, disp8(hw))),
                0x8D | 0x8F => {
                    stack.push(target(pc, disp8(hw)));
                    delay(trace);
                    pc += 4;
                    continue;
                }
                0xC7 => {
                    trace.pool_data.insert((pc & !3) + 4 + (hw & 0xFF) as u32 * 4);
                }
                _ => {}
            }
            // RTS, RTE, JMP @Rn, BRAF Rn: the path ends after the delay slot
            let ends = hw == 0x000B || hw == 0x002B || hw & 0xF0FF == 0x402B;
            let braf = hw & 0xF0FF == 0x0023;
            if braf && let Some((table, count)) = switch_table(image, pc) {
                trace.tables.push((table, count));
                for k in 0..count {
                    trace.pool_data.insert(table + 2 * k);
                    if let Some(e) = image.hw(table + 2 * k) {
                        stack.push((pc as i64 + 4 + e as i16 as i64) as u32);
                    }
                }
            }
            if ends || braf {
                delay(trace);
                break;
            }
            pc += 2;
        }
    }
}

pub fn analyze_sh4(obj: &mut ObjInfo) -> Result<()> {
    ensure!(obj.architecture == ObjArchitecture::Sh4, "not an SH-4 object");
    ensure!(obj.kind == ObjKind::Executable, "SH-4 analysis expects an executable");
    let image = Image::new(obj);

    let mut roots: Vec<u32> = Vec::new();
    if let Some(entry) = obj.entry {
        roots.push(entry as u32);
    }
    for (_, symbol) in obj.symbols.iter() {
        if symbol.kind == ObjSymbolKind::Function && symbol.section.is_some() {
            roots.push(symbol.address as u32);
        }
    }
    // Scan code sections too: they hold tables. A pointer's high halfword (0x8C..) is an
    // undefined opcode, so a word that points at code isn't an instruction.
    let mut data_words = Vec::new();
    for (i, &(start, end, _, _)) in image.ranges.iter().enumerate() {
        let bytes = &image.data[i];
        for off in (0..(end - start) as usize & !3).step_by(4) {
            let v = u32::from_le_bytes(bytes[off..off + 4].try_into().unwrap());
            if image.plausible_code(v) {
                data_words.push((start + off as u32, v));
                roots.push(v);
            }
        }
    }

    let mut trace = Trace::default();
    let mut pending_pools = 0;
    loop {
        while let Some(root) = roots.pop() {
            // every root is a call, pointer or symbol target, so it's a function even if a
            // tail call's BRA already traced into it
            if trace.functions.contains(&root) || !image.plausible_code(root) {
                continue;
            }
            trace.functions.insert(root);
            trace_function(&image, root, &mut trace, &mut roots);
        }
        // pool words that point at code are function pointers (JSR targets, tables)
        let pools: Vec<u32> = trace.pool_words.iter().copied().collect();
        if pools.len() == pending_pools {
            break;
        }
        pending_pools = pools.len();
        for p in pools {
            if let Some(v) = image.word(p)
                && image.plausible_code(v)
                && !trace.functions.contains(&v)
            {
                roots.push(v);
            }
        }
    }
    log::info!(
        "SH-4: {} functions, {} instructions, {} pool words, {} switch tables",
        trace.functions.len(),
        trace.code.len(),
        trace.pool_words.len(),
        trace.tables.len()
    );

    add_functions(obj, &trace)?;

    // Relocations
    let mut relocs: BTreeMap<u32, (ObjRelocKind, u32)> = BTreeMap::new();
    for &p in &trace.pool_words {
        // any section, .bss included (it isn't in the image)
        if let Some(v) = image.word(p)
            && obj.sections.at_address(v).is_ok()
            && p & 3 == 0
        {
            relocs.insert(p, (ObjRelocKind::Absolute, v));
        }
    }
    for &(pc, t, is_call) in &trace.branches {
        if is_call || trace.functions.contains(&t) {
            relocs.insert(pc, (ObjRelocKind::ShInd12w, t));
        }
    }
    for &(p, v) in &data_words {
        if trace.functions.contains(&v)
            && !trace.code.contains(&p)
            && !trace.code.contains(&(p + 2))
        {
            relocs.insert(p, (ObjRelocKind::Absolute, v));
        }
    }
    let mut count = 0;
    for (source, (kind, t)) in relocs {
        if add_reloc(obj, source, kind, t)? {
            count += 1;
        }
    }
    log::info!("SH-4: {count} relocations");
    Ok(())
}

fn add_functions(obj: &mut ObjInfo, trace: &Trace) -> Result<()> {
    let starts: Vec<u32> = trace.functions.iter().copied().collect();
    for (i, &address) in starts.iter().enumerate() {
        let (section_index, section) = obj.sections.at_address(address)?;
        let section_end = (section.address + section.size) as u32;
        let next = starts.get(i + 1).copied().unwrap_or(section_end).min(section_end);
        if obj
            .symbols
            .at_section_address(section_index, address)
            .any(|(_, s)| s.kind == ObjSymbolKind::Function)
        {
            continue;
        }
        if obj
            .symbols
            .for_section_range(section_index, ..address)
            .rev()
            .find(|(_, s)| s.kind == ObjSymbolKind::Function && s.size_known)
            .is_some_and(|(_, s)| address < (s.address + s.size) as u32)
        {
            continue;
        }
        obj.add_symbol(
            ObjSymbol {
                name: create_auto_symbol_name("fn", obj.module_id, address),
                address: address as u64,
                section: Some(section_index),
                size: (next - address) as u64,
                size_known: true,
                kind: ObjSymbolKind::Function,
                align: Some(2),
                ..Default::default()
            },
            false,
        )?;
    }
    Ok(())
}

/// The symbol a relocation targets: a function or object at the address, else a new label
fn reloc_target(obj: &mut ObjInfo, target: u32, kind: ObjRelocKind) -> Result<(SymbolIndex, i64)> {
    let (section_index, section) = obj.sections.at_address(target)?;
    let is_code = section.kind == ObjSectionKind::Code;
    if let Some((idx, _)) = obj
        .symbols
        .at_section_address(section_index, target)
        .find(|(_, s)| s.kind != ObjSymbolKind::Section)
    {
        return Ok((idx, 0));
    }
    if let Some((idx, symbol)) =
        obj.symbols.for_relocation(SectionAddress::new(section_index, target), kind)?
        && !is_code
    {
        return Ok((idx, target as i64 - symbol.address as i64));
    }
    let idx = obj.symbols.add_direct(ObjSymbol {
        name: create_auto_symbol_name("lbl", obj.module_id, target),
        address: target as u64,
        section: Some(section_index),
        kind: if is_code { ObjSymbolKind::Unknown } else { ObjSymbolKind::Object },
        ..Default::default()
    })?;
    Ok((idx, 0))
}

fn add_reloc(obj: &mut ObjInfo, source: u32, kind: ObjRelocKind, target: u32) -> Result<bool> {
    let (source_section, _) = obj.sections.at_address(source)?;
    if obj.blocked_relocation_sources.contains(SectionAddress::new(source_section, source)) {
        return Ok(false);
    }
    let (target_symbol, addend) = reloc_target(obj, target, kind)?;
    let reloc = ObjReloc { kind, target_symbol, addend, module: None };
    Ok(obj.sections[source_section].relocations.insert(source, reloc).is_ok())
}
