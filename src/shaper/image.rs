// Canonical x86-64 executable layouts for a closed literal entry.
// All references in the startup code are relative; neither target needs
// address fixups in its code, nor writable executable mappings.
const ELF_ENTRY: &[u8] = include_bytes!("runtime/elf.bin");
const PE_ENTRY: &[u8] = include_bytes!("runtime/pe.bin");

fn put(image: &mut [u8], at: usize, bytes: &[u8]) {
    image[at..at + bytes.len()].copy_from_slice(bytes);
}
fn half(image: &mut [u8], at: usize, value: u16) {
    put(image, at, &value.to_le_bytes());
}
fn word(image: &mut [u8], at: usize, value: u32) {
    put(image, at, &value.to_le_bytes());
}
fn wide(image: &mut [u8], at: usize, value: u64) {
    put(image, at, &value.to_le_bytes());
}

pub(crate) fn literal(value: u16, windows: bool) -> Vec<u8> {
    let (mut image, leaf) = if windows {
        (pe(), 0x400)
    } else {
        (elf(), 0x2000)
    };
    put(&mut image, leaf, &super::load_public_result(value));
    image[leaf + 5] = 0xc3;
    image
}

/// Select the immediate ADD form for a closed two-literal arithmetic block.
pub(crate) fn addition(left: u16, addends: &[u16], windows: bool) -> Vec<u8> {
    let mut code = super::load_public_result(left).to_vec();
    for n in addends {
        let [lo, hi] = n.to_le_bytes();
        code.extend([5, lo, hi, 0, 0]);
    }
    code.push(0xc3);
    public_leaf(&code, windows)
}
pub(crate) fn public_leaf(code: &[u8], windows: bool) -> Vec<u8> {
    let size = code.len();
    assert!(
        (6..=super::MAX_CODE_SIZE).contains(&size),
        "public native code size out of bounds"
    );
    let mut image = literal(0, windows);
    let at = if windows {
        let raw_size = size.next_multiple_of(512);
        let extra = raw_size - 512;
        if extra > 0 {
            let rdata = image[0x600..0x800].to_vec();
            image.resize(0x800 + extra, 0);
            image[0x600..0x600 + extra].fill(0);
            put(&mut image, 0x600 + extra, &rdata);
            word(&mut image, 0x98 + 4, (0x200 + raw_size) as u32);
            word(&mut image, 0x98 + 240 + 40 + 16, raw_size as u32);
            word(&mut image, 0x98 + 240 + 80 + 20, (0x600 + extra) as u32);
        }
        word(&mut image, 0x98 + 240 + 40 + 8, size as u32);
        0x400
    } else {
        image.resize(0x2000 + size, 0);
        for offset in [0xd0, 0xd8, 0x2a0] {
            wide(&mut image, offset, size as u64);
        }
        0x2000
    };
    put(&mut image, at, code);
    image
}
fn elf() -> Vec<u8> {
    let mut image = vec![0; 0x2006];
    put(&mut image, 0, b"\x7fELF\x02\x01\x01");
    half(&mut image, 16, 3); // ET_DYN
    half(&mut image, 18, 62);
    word(&mut image, 20, 1);
    wide(&mut image, 24, 0x1000);
    wide(&mut image, 32, 64);
    wide(&mut image, 40, 0x200);
    for (offset, value) in [(52, 64), (54, 56), (56, 4), (58, 64), (60, 4), (62, 3)] {
        half(&mut image, offset, value);
    }
    for (index, (ty, perm, start, size, align)) in [
        (1, 4, 0, 0x300, 0x1000),
        (1, 5, 0x1000, ELF_ENTRY.len() as u64, 0x1000),
        (1, 5, 0x2000, 6, 0x1000),
        (0x6474e551, 6, 0, 0, 16),
    ]
    .into_iter()
    .enumerate()
    {
        let p = 64 + index * 56;
        word(&mut image, p, ty);
        word(&mut image, p + 4, perm);
        for field in [8, 16, 24] {
            wide(&mut image, p + field, start);
        }
        wide(&mut image, p + 32, size);
        wide(&mut image, p + 40, size);
        wide(&mut image, p + 48, align);
    }
    let names = b"\0.text\0.maiword\0.shstrtab\0";
    put(&mut image, 0x180, names);
    for (i, (name, ty, flags, addr, offset, len)) in [
        (1, 1, 6, 0x1000, 0x1000, ELF_ENTRY.len() as u64),
        (7, 1, 6, 0x2000, 0x2000, 6),
        (16, 3, 0, 0, 0x180, names.len() as u64),
    ]
    .into_iter()
    .enumerate()
    {
        let h = 0x200 + (i + 1) * 64;
        word(&mut image, h, name);
        word(&mut image, h + 4, ty);
        wide(&mut image, h + 8, flags);
        wide(&mut image, h + 16, addr);
        wide(&mut image, h + 24, offset);
        wide(&mut image, h + 32, len);
        wide(&mut image, h + 48, 1);
    }
    put(&mut image, 0x1000, ELF_ENTRY);
    image
}

fn pe() -> Vec<u8> {
    let mut image = vec![0; 0x800];
    put(&mut image, 0, b"MZ");
    word(&mut image, 60, 0x80);
    put(&mut image, 0x80, b"PE\0\0");
    half(&mut image, 0x84, 0x8664);
    half(&mut image, 0x86, 3);
    half(&mut image, 0x94, 240);
    half(&mut image, 0x96, 0x22);
    let opt = 0x98;
    half(&mut image, opt, 0x20b);
    for (n, v) in [
        (4, 0x400),
        (8, 0x200),
        (16, 0x1000),
        (20, 0x1000),
        (32, 4096),
        (36, 512),
        (56, 0x4000),
        (60, 512),
        (108, 16),
    ] {
        word(&mut image, opt + n, v);
    }
    wide(&mut image, opt + 24, 0x140000000);
    for (n, v) in [(40, 6), (48, 6), (68, 3), (70, 0x8160)] {
        half(&mut image, opt + n, v);
    }
    for (n, v) in [(72, 0x100000), (80, 0x1000), (88, 0x100000), (96, 0x1000)] {
        wide(&mut image, opt + n, v);
    }
    for (dir, rva, size) in [
        (1, 0x3000, 40),
        (3, 0x3110, 12),
        (5, 0x3140, 12),
        (12, 0x3060, 32),
    ] {
        word(&mut image, opt + 112 + dir * 8, rva);
        word(&mut image, opt + 116 + dir * 8, size);
    }
    for (i, (name, rva, raw, size, perm)) in [
        (
            &b".text"[..],
            0x1000,
            0x200,
            PE_ENTRY.len() as u32,
            0x60000020,
        ),
        (&b".maiword"[..], 0x2000, 0x400, 6, 0x60000020),
        (&b".rdata"[..], 0x3000, 0x600, 0x14c, 0x40000040),
    ]
    .into_iter()
    .enumerate()
    {
        let h = opt + 240 + 40 * i;
        put(&mut image, h, name);
        for (off, v) in [(8, size), (12, rva), (16, 512), (20, raw), (36, perm)] {
            word(&mut image, h + off, v);
        }
    }
    put(&mut image, 0x200, PE_ENTRY);
    let data = 0x600;
    for (off, v) in [
        (0, 0x3040),
        (12, 0x3080),
        (16, 0x3060),
        (0x110, 0x1000),
        (0x114, 0x1000 + PE_ENTRY.len() as u32),
        (0x118, 0x3120),
        (0x140, 0x1000),
        (0x144, 12),
    ] {
        word(&mut image, data + off, v);
    }
    for (i, (off, name)) in [
        (0xa0, &b"GetStdHandle\0"[..]),
        (0xb0, &b"WriteFile\0"[..]),
        (0xc0, &b"ExitProcess\0"[..]),
    ]
    .into_iter()
    .enumerate()
    {
        for table in [0x40, 0x60] {
            wide(&mut image, data + table + i * 8, 0x3000 + off as u64);
        }
        put(&mut image, data + off + 2, name);
    }
    put(&mut image, data + 0x80, b"KERNEL32.dll\0");
    put(&mut image, data + 0x120, &[1, 4, 1, 0, 4, 0x82, 0, 0]); // UWOP_ALLOC_SMALL, 72 bytes
    image
}

/// A credential program has two distinct entry points. OS launch always
/// denies acquisition. The hosted leaf is a position-independent leaf with
/// no imports, relocations, spills or application-selected addresses.
pub(crate) fn credential(
    plan: &crate::check::native::CredentialEntry,
    windows: bool,
) -> Result<Vec<u8>, String> {
    use sha2::{Digest, Sha256};
    let result = plan.result();
    let mut image = literal(result, windows);
    let (start, size, leaf) = if windows {
        (512, 131, 1024)
    } else {
        (4096, 89, 8192)
    };
    image[start..start + size].fill(0xcc);
    image[leaf..leaf + 6].fill(0xcc);
    let mut deny = Vec::new();
    if windows {
        deny.extend([0x48, 0x83, 0xec, 72, 0xb9, 1, 0, 0, 0, 0xff, 0x15]);
        let next = deny.len() as i32 + 4;
        deny.extend((0x2070i32 - next).to_le_bytes());
    } else {
        deny.extend([0xbf, 1, 0, 0, 0, 0xb8, 60, 0, 0, 0, 0x0f, 0x05]);
    }
    deny.extend([0x0f, 0x0b]);
    put(&mut image, start, &deny);
    if windows {
        word(&mut image, 0x714, 0x1000 + deny.len() as u32);
    }
    let (hosted, storage) = super::functions::hosted(plan, windows)?;
    put(&mut image, start + 32, &hosted);
    let length = image.len() as u64;
    image.resize(image.len().next_multiple_of(4096), 0);
    image.extend(b"MAIHOST\x03\x01\x02\x03\x04");
    image.extend(plan.source_digest());
    image.extend(storage);
    image.extend(plan.steps().iter().map(|step| step.evidence()));
    image.extend(b"MAIINSCR");
    image.extend([2, 1, 1, 4, if windows { 1 } else { 2 }, 3]);
    image.extend(result.to_le_bytes());
    image.extend(length.to_le_bytes());
    let digest = Sha256::digest(&image);
    image.extend(digest);
    Ok(image)
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::{fs, process::Command};

    #[test]
    fn council_rejects_every_single_bit_change_to_the_hosted_leaf() {
        use crate::{check, council, lexer, parser, project::AdmittedProject};
        use sha2::{Digest, Sha256};
        let source = "function main(input:UnseenSource<u16>)->u16 { bind x to UnseenSource.read(input) bind b to x == 7 return 19 }";
        let programs = [parser::parse(lexer::lex(source).unwrap(), source.len()).unwrap()];
        let imports = [Default::default()];
        let project = AdmittedProject::untrusted_fixture(&programs, &imports).unwrap();
        let plan = check::check(&project).unwrap().credential_entry().unwrap();
        for windows in [false, true] {
            let image = credential(&plan, windows).unwrap();
            let (claim, _) = council::credential::replay_read_discard(&image).unwrap();
            let start = claim.entry().as_ptr() as usize - image.as_ptr() as usize;
            let end = image.len() - 32;
            for byte in start..start + claim.entry().len() {
                for bit in 0..8 {
                    let mut modified = image.clone();
                    modified[byte] ^= 1 << bit;
                    let digest = Sha256::digest(&modified[..end]);
                    modified[end..].copy_from_slice(&digest);
                    assert!(
                        council::credential::replay_read_discard(&modified).is_err(),
                        "accepted mutation at byte {byte}, bit {bit}, windows={windows}"
                    );
                }
            }
        }
    }

    #[test]
    #[cfg(all(target_arch = "x86_64", any(target_os = "linux", windows)))]
    fn executes_owned_image() {
        for windows in [false, true] {
            let image = literal(0x8142, windows);
            crate::council::linked::inspect(&image, windows, 0x8142).unwrap();
            crate::council::literal::check(&image, windows, 0x8142).unwrap();
        }
        let dir = std::env::temp_dir().join(format!("forge-image-{}", std::process::id()));
        crate::staging::create(&dir).unwrap();
        let path = dir.join(format!("public{}", std::env::consts::EXE_SUFFIX));
        for n in [0, 9, 10, 10000, u16::MAX] {
            fs::write(&path, literal(n, cfg!(windows))).unwrap();
            #[cfg(unix)]
            {
                use std::os::unix::fs::PermissionsExt;
                fs::set_permissions(&path, fs::Permissions::from_mode(0o700)).unwrap();
            }
            let run = Command::new(&path).output().unwrap();
            assert!(run.status.success(), "{:?}", run.status);
            assert_eq!(run.stdout, format!("{n}\n").as_bytes());
        }
        fs::remove_dir_all(dir).unwrap();
    }
}
