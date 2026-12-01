use anyhow::{Result, bail, ensure};

use crate::obj::{
    ObjArchitecture, ObjInfo, ObjKind, ObjSection, ObjSectionKind, ObjSymbol, ObjSymbolFlagSet,
    ObjSymbolFlags, ObjSymbolKind,
};

pub const MWO3_MAGIC: [u8; 4] = *b"MWo3";
pub const MWO3_HEADER_SIZE: u32 = 0x40;

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Mwo3Header {
    pub id: u32,
    pub load_address: u32,
    pub text_size: u32,
    pub data_size: u32,
    pub bss_size: u32,
    pub ctors_start: u32,
    pub ctors_end: u32,
    pub name: String,
}

impl Mwo3Header {
    pub fn parse(buf: &[u8]) -> Result<Self> {
        ensure!(buf.len() >= MWO3_HEADER_SIZE as usize, "file too small for an MWo3 header");
        ensure!(buf[0..4] == MWO3_MAGIC, "not an MWo3 overlay (bad magic)");
        let word = |o: usize| u32::from_le_bytes(buf[o..o + 4].try_into().unwrap());
        let name_bytes = &buf[0x20..0x40];
        let name_len = name_bytes.iter().position(|&b| b == 0).unwrap_or(name_bytes.len());
        Ok(Self {
            id: word(0x04),
            load_address: word(0x08),
            text_size: word(0x0C),
            data_size: word(0x10),
            bss_size: word(0x14),
            ctors_start: word(0x18),
            ctors_end: word(0x1C),
            name: String::from_utf8_lossy(&name_bytes[..name_len]).into_owned(),
        })
    }

    pub fn text_address(&self) -> u32 { self.load_address + MWO3_HEADER_SIZE }

    pub fn data_address(&self) -> u32 { self.text_address() + self.text_size }

    pub fn bss_address(&self) -> u32 { self.data_address() + self.data_size }

    pub fn to_bytes(&self) -> [u8; MWO3_HEADER_SIZE as usize] {
        let mut out = [0u8; MWO3_HEADER_SIZE as usize];
        out[0..4].copy_from_slice(&MWO3_MAGIC);
        for (o, v) in [
            (0x04, self.id),
            (0x08, self.load_address),
            (0x0C, self.text_size),
            (0x10, self.data_size),
            (0x14, self.bss_size),
            (0x18, self.ctors_start),
            (0x1C, self.ctors_end),
        ] {
            out[o..o + 4].copy_from_slice(&v.to_le_bytes());
        }
        let name = self.name.as_bytes();
        let n = name.len().min(0x20);
        out[0x20..0x20 + n].copy_from_slice(&name[..n]);
        out
    }
}

fn section(
    name: &str,
    kind: ObjSectionKind,
    address: u32,
    data: &[u8],
    size: u32,
    file_offset: u32,
    index: u32,
) -> ObjSection {
    ObjSection {
        name: name.to_string(),
        kind,
        address: address as u64,
        size: size as u64,
        data: data.to_vec(),
        align: 16,
        elf_index: index,
        relocations: Default::default(),
        virtual_address: Some(address as u64),
        file_offset: file_offset as u64,
        section_known: true,
        splits: Default::default(),
    }
}

pub fn process_mwo3(buf: &[u8], name: &str, rodata_address: Option<u32>) -> Result<ObjInfo> {
    let header = Mwo3Header::parse(buf)?;
    let expected =
        MWO3_HEADER_SIZE as usize + header.text_size as usize + header.data_size as usize;
    if buf.len() != expected {
        bail!("MWo3 size mismatch: file is {:#X} bytes, header says {:#X}", buf.len(), expected);
    }
    ensure!(
        header.ctors_start <= header.ctors_end,
        "MWo3 ctor table end {:#X} before start {:#X}",
        header.ctors_end,
        header.ctors_start
    );

    let text_off = MWO3_HEADER_SIZE;
    let data_off = text_off + header.text_size;
    let data_end_off = data_off + header.data_size;
    let to_off = |addr: u32| addr - header.load_address;

    let mut sections = vec![section(
        ".text",
        ObjSectionKind::Code,
        header.text_address(),
        &buf[text_off as usize..data_off as usize],
        header.text_size,
        text_off,
        0,
    )];
    let rodata_off = match rodata_address {
        Some(addr) => {
            ensure!(
                addr >= header.data_address() && addr <= header.bss_address(),
                "rodata address {:#X} outside the data range {:#X}..{:#X}",
                addr,
                header.data_address(),
                header.bss_address()
            );
            to_off(addr)
        }
        None => data_end_off,
    };
    sections.push(section(
        ".data",
        ObjSectionKind::Data,
        header.data_address(),
        &buf[data_off as usize..rodata_off as usize],
        rodata_off - data_off,
        data_off,
        1,
    ));
    if rodata_off < data_end_off {
        sections.push(section(
            ".rodata",
            ObjSectionKind::ReadOnlyData,
            header.load_address + rodata_off,
            &buf[rodata_off as usize..data_end_off as usize],
            data_end_off - rodata_off,
            rodata_off,
            sections.len() as u32,
        ));
    }
    if header.bss_size > 0 {
        sections.push(section(
            ".bss",
            ObjSectionKind::Bss,
            header.bss_address(),
            &[],
            header.bss_size,
            0,
            sections.len() as u32,
        ));
    }

    let mut obj = ObjInfo::new(
        ObjKind::Executable,
        ObjArchitecture::Mips,
        name.to_string(),
        vec![],
        sections,
    );
    obj.entry = None;

    if header.ctors_end > header.ctors_start {
        if let Ok((section_index, _)) = obj.sections.at_address(header.ctors_start) {
            obj.add_symbol(
                ObjSymbol {
                    name: "_ctors".to_string(),
                    address: header.ctors_start as u64,
                    section: Some(section_index),
                    size: (header.ctors_end - header.ctors_start) as u64,
                    size_known: true,
                    flags: ObjSymbolFlagSet(ObjSymbolFlags::Global.into()),
                    kind: ObjSymbolKind::Object,
                    ..Default::default()
                },
                true,
            )?;
        }
    }
    Ok(obj)
}
