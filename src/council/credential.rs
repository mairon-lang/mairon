//! One closed hosted ABI. The OS entry fails without a host. The separately
//! measured leaf receives an owned, nonempty protected page and its public
//! extent in the platform C ABI. It never loads a byte from that page.
use sha2::{Digest, Sha256};

const HEADER: usize = 24;
const FOOTER: usize = HEADER + 32;
// Versioned obligation sequence: consume host grant; read exactly one u16 to
// locked storage; clear full extent; return public word. No payload field.
// Version 3 binds the source snapshot as well as the storage ABI and destruction boundary. Register
// numbers are x86 encoding numbers. The final fields name the first offset
// after the wipe loop and the RET offset. No caller-supplied policy flags.
const CONTRACT: &[u8] = b"MAIHOST\x03\x01\x02\x03\x04";
const STORAGE_SIZE: usize = 4;

pub struct CheckedReadDiscard<'a> {
    windows: bool,
    result: u16,
    entry: &'a [u8],
    source_digest: &'a [u8],
}

impl CheckedReadDiscard<'_> {
    pub fn windows(&self) -> bool {
        self.windows
    }
    pub fn result(&self) -> u16 {
        self.result
    }
    // The host authenticates the full image and does not consume source evidence.
    #[allow(dead_code)]
    pub fn source_digest(&self) -> &[u8] {
        self.source_digest
    }
    pub fn entry(&self) -> &[u8] {
        self.entry
    }
}
pub fn replay_read_discard(bytes: &[u8]) -> Result<(CheckedReadDiscard<'_>, &[u8]), String> {
    let base = bytes
        .len()
        .checked_sub(FOOTER)
        .ok_or("missing hosted Inscription")?;
    let header = &bytes[base..base + HEADER];
    if &header[..12] != b"MAIINSCR\x02\x01\x01\x04" || header[13] != 3 {
        return Err("unsupported hosted Inscription".into());
    }
    let windows = match header[12] {
        1 => true,
        2 => false,
        _ => return Err("unsupported hosted target".into()),
    };
    let length = if windows { 2048usize } else { 8198usize };
    let pad = length.next_multiple_of(4096);
    let source = pad + CONTRACT.len();
    let storage = source + 32;
    let steps_start = storage + STORAGE_SIZE;
    if base < steps_start
        || base > steps_start + 1024
        || header[16..] != (length as u64).to_le_bytes()
        || !bytes[pad..base].starts_with(CONTRACT)
        || bytes[length..pad].iter().any(|b| *b != 0)
    {
        return Err("invalid hosted evidence layout".into());
    }
    if Sha256::digest(&bytes[..base + HEADER])[..] != bytes[base + HEADER..] {
        return Err("hosted Inscription digest mismatch".into());
    }
    // A word is the sole live slot after acquisition. A move consumes and
    // transfers it; a total comparison consumes it and yields a protected
    // Boolean. The terminal rule destroys the final slot in either state.
    let steps = &bytes[steps_start..base];
    let mut boolean = false;
    for &step in steps {
        match (boolean, step) {
            (false, 1) | (true, 2) => (),
            (false, 16..=21) | (true, 32..=33) => boolean = true,
            _ => return Err("invalid protected lifetime derivation".into()),
        }
    }
    let result = u16::from_le_bytes(header[14..16].try_into().unwrap());
    let image = &bytes[..length];
    let shape = super::layout::check(image, windows, true)?;
    let (start, size, leaf) = (shape.start, shape.size, shape.leaf);
    let startup = &image[start..start + size];
    // Check OS entry instructions, including the relative address of the
    // approved ExitProcess IAT slot. A hostless process cannot reach the leaf.
    let denial: &[u8] = if windows {
        &[
            0x48, 0x83, 0xec, 88, 0xb9, 1, 0, 0, 0, 0xff, 0x15, 0x61, 0x20, 0, 0, 0x0f, 0x0b,
        ]
    } else {
        &[0xbf, 1, 0, 0, 0, 0xb8, 60, 0, 0, 0, 0x0f, 0x05, 0x0f, 0x0b]
    };
    if !startup.starts_with(denial)
        || startup[denial.len()..32]
            .iter()
            .chain(&startup[49..])
            .any(|b| *b != 0xcc)
        || image[leaf..leaf + 6] != [0xcc; 6]
    {
        return Err("invalid hostless entry or hosted code padding".into());
    }
    let entry = &startup[32..49];
    // The erasure rule ends in RET. Here its loop falls through to a public
    // immediate and then RET. The two fragments touch disjoint state.
    let mut wipe = [0u8; 12];
    wipe[..11].copy_from_slice(&entry[..11]);
    wipe[11] = 0xc3;
    if !super::erase::page_wipe(&wipe, windows)
        || entry[11] != 0xb8
        || entry[12..14] != result.to_le_bytes()
        || entry[14..] != [0, 0, 0xc3]
    {
        return Err("invalid hosted erasure or public return".into());
    }
    // Reconstruct from the validated machine operands and instruction
    // boundaries. A well-formed record for the other ABI cannot be reused.
    if bytes[storage..steps_start] != [entry[1], entry[8] & 7, 11, 16] {
        return Err("hosted storage evidence disagrees with executable".into());
    }
    Ok((
        CheckedReadDiscard {
            windows,
            result,
            entry,
            source_digest: &bytes[source..storage],
        },
        steps,
    ))
}
