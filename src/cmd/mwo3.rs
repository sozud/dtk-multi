use std::io::Write;

use anyhow::{Result, anyhow};
use argp::FromArgs;
use typed_path::Utf8NativePathBuf;

use crate::{
    util::{
        file::buf_writer,
        mwo3::{MWO3_HEADER_SIZE, Mwo3Header, process_mwo3},
        path::native_path,
    },
    vfs::open_file,
};

#[derive(FromArgs, PartialEq, Debug)]
/// Commands for processing Metrowerks PS2 overlays (MWo3).
#[argp(subcommand, name = "mwo3")]
pub struct Args {
    #[argp(subcommand)]
    command: SubCommand,
}

#[derive(FromArgs, PartialEq, Debug)]
#[argp(subcommand)]
enum SubCommand {
    Info(InfoArgs),
    Elf2Mwo3(Elf2Mwo3Args),
}

#[derive(FromArgs, PartialEq, Eq, Debug)]
/// Creates an MWo3 overlay from a linked ELF.
#[argp(subcommand, name = "elf2mwo3")]
pub struct Elf2Mwo3Args {
    #[argp(positional, from_str_fn(native_path))]
    /// linked ELF
    elf_file: Utf8NativePathBuf,
    #[argp(positional, from_str_fn(native_path))]
    /// output MWo3 file
    out_file: Utf8NativePathBuf,
    #[argp(option)]
    /// original file name stored in the header
    name: String,
    #[argp(option, default = "0")]
    /// overlay id
    id: u32,
}

#[derive(FromArgs, PartialEq, Eq, Debug)]
/// Views MWo3 overlay information.
#[argp(subcommand, name = "info")]
pub struct InfoArgs {
    #[argp(positional, from_str_fn(native_path))]
    /// MWo3 file
    file: Utf8NativePathBuf,
    #[argp(option, from_str_fn(parse_hex))]
    /// address where .rodata starts inside the initialized data
    rodata: Option<u32>,
}

fn parse_hex(s: &str) -> Result<u32, String> {
    u32::from_str_radix(s.trim_start_matches("0x"), 16).map_err(|e| e.to_string())
}

pub fn run(args: Args) -> Result<()> {
    match args.command {
        SubCommand::Info(c_args) => info(c_args),
        SubCommand::Elf2Mwo3(c_args) => elf2mwo3(c_args),
    }
}

fn elf2mwo3(args: Elf2Mwo3Args) -> Result<()> {
    use object::{Object, ObjectSection, ObjectSegment, ObjectSymbol};

    let mut file = open_file(&args.elf_file, true)?;
    let data = file.map()?;
    let elf = object::read::File::parse(data)?;
    let text = elf.section_by_name(".text").ok_or_else(|| anyhow!("no .text section"))?;
    let text_address = text.address() as u32;
    let load_address = text_address
        .checked_sub(MWO3_HEADER_SIZE)
        .ok_or_else(|| anyhow!(".text at {text_address:#X} leaves no room for the header"))?;

    let mut loaded = Vec::new();
    for g in elf.segments() {
        let address = g.address() as u32;
        let bytes = g.data()?;
        if address + bytes.len() as u32 <= text_address {
            continue;
        }
        let skip = text_address.saturating_sub(address);
        loaded.push((address + skip, &bytes[skip as usize..]));
    }
    let image_end = loaded.iter().map(|(a, b)| a + b.len() as u32).max().unwrap_or(text_address);
    let mut image = vec![0u8; (image_end - text_address) as usize];
    for (address, bytes) in &loaded {
        let start = (address - text_address) as usize;
        image[start..start + bytes.len()].copy_from_slice(bytes);
    }
    let text_size = text.size() as u32;
    let bss_size = match elf.section_by_name(".bss") {
        Some(s) if s.size() > 0 => s.size() as u32,
        Some(s) => elf
            .segments()
            .find(|g| g.address() == s.address())
            .map(|g| g.size() as u32)
            .unwrap_or(0),
        None => 0,
    };
    let symbol =
        |name: &str| elf.symbols().find(|s| s.name() == Ok(name)).map(|s| s.address() as u32);
    let data_end = image_end;
    let (ctors_start, ctors_end) = match (symbol("_ctors"), symbol("_ctors_end")) {
        (Some(a), Some(b)) => (a, b),
        _ => (data_end, data_end),
    };
    let header = Mwo3Header {
        id: args.id,
        load_address,
        text_size,
        data_size: image.len() as u32 - text_size,
        bss_size,
        ctors_start,
        ctors_end,
        name: args.name,
    };
    let mut out = buf_writer(&args.out_file)?;
    out.write_all(&header.to_bytes())?;
    out.write_all(&image)?;
    out.flush()?;
    Ok(())
}

fn info(args: InfoArgs) -> Result<()> {
    let mut file = open_file(&args.file, true)?;
    let data = file.map()?;
    let header = Mwo3Header::parse(data)?;
    println!("{}: MWo3 overlay {:?} (id {})", args.file, header.name, header.id);
    println!("Load address: {:#010X}", header.load_address);
    println!(
        ".text {:#010X}..{:#010X} ({:#X})",
        header.text_address(),
        header.data_address(),
        header.text_size
    );
    println!(
        "data  {:#010X}..{:#010X} ({:#X})",
        header.data_address(),
        header.bss_address(),
        header.data_size
    );
    println!(
        ".bss  {:#010X}..{:#010X} ({:#X})",
        header.bss_address(),
        header.bss_address() + header.bss_size,
        header.bss_size
    );
    println!("Ctors {:#010X}..{:#010X}", header.ctors_start, header.ctors_end);
    let round_trip = header.to_bytes()[..] == data[..header.to_bytes().len()];
    println!("Header round-trips: {}", if round_trip { "yes" } else { "NO" });

    let obj = process_mwo3(data, &header.name, args.rodata)?;
    println!("\nSections:");
    for (_, section) in obj.sections.iter() {
        println!(
            "  {:<8} {:#010X}..{:#010X} size {:#X} file offset {:#X}",
            section.name,
            section.address,
            section.address + section.size,
            section.size,
            section.file_offset
        );
    }
    Ok(())
}
