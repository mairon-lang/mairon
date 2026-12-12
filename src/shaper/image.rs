// Canonical x86-64 executable layouts for public 64-bit signed/unsigned and hosted entries.
// All references in the startup code are relative; neither target needs
// address fixups in its code, nor writable executable mappings.
use crate::check::native::IntRep;

pub(crate) const WIN_ENTRY_SIZE: usize = 176;
pub(crate) const ELF_ENTRY_SIZE: usize = 128;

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

/// Position-independent startup stub that calls `result_leaf` (at entry + 0x1000),
/// formats the 64-bit unsigned (`signed = false`) or signed (`signed = true`)
/// integer in RAX as decimal + LF, writes it to stdout, and exits.
pub(crate) fn entry_stub(windows: bool, signed: bool) -> Vec<u8> {
    let mut code = Vec::new();
    let emit_rel32 = |code: &mut Vec<u8>, op: &[u8], target: usize| {
        code.extend_from_slice(op);
        let next_ip = code.len() + 4;
        let rel = (target as isize - next_ip as isize) as i32;
        code.extend_from_slice(&rel.to_le_bytes());
    };
    if windows {
        code.extend([0x48, 0x83, 0xec, 88]); // sub rsp, 88 (16-byte aligned before CALL)
        code.extend([0xb9, 0xf5, 0xff, 0xff, 0xff]); // mov ecx, -11 (STD_OUTPUT_HANDLE)
        emit_rel32(&mut code, &[0xff, 0x15], 0x2060); // call [rip + stdout_slot]
        code.extend([0x48, 0x89, 0x44, 0x24, 48]); // mov [rsp+48], rax
    } else {
        code.extend([0x48, 0x83, 0xec, 96]); // sub rsp, 96 (16-byte aligned before CALL)
    }
    emit_rel32(&mut code, &[0xe8], 0x1000); // call result_leaf
    code.extend([0x4c, 0x8d, 0x54, 0x24, 79]); // lea r10, [rsp+79]
    code.extend([0x41, 0xc6, 0x02, 10]); // mov byte ptr [r10], 10 ('\n')
    code.extend([0x41, 0xbb, 10, 0, 0, 0]); // mov r11d, 10
    code.extend([0x41, 0xb8, 1, 0, 0, 0]); // mov r8d, 1
    if signed {
        code.extend([0x45, 0x31, 0xc9]); // xor r9d, r9d (is_negative = 0)
        code.extend([0x48, 0x85, 0xc0]); // test rax, rax
        code.extend([0x79, 6]); // jns +6
        code.extend([0x48, 0xf7, 0xd8]); // neg rax (handles i64::MIN cleanly as u64)
        code.extend([0x41, 0xff, 0xc1]); // inc r9d
    }
    let digit_loop = code.len();
    code.extend([0x31, 0xd2]); // xor edx, edx
    code.extend([0x49, 0xf7, 0xf3]); // div r11 (64-bit unsigned RDX:RAX / 10)
    code.extend([0x80, 0xc2, 48]); // add dl, '0'
    code.extend([0x49, 0xff, 0xca]); // dec r10
    code.extend([0x41, 0x88, 0x12]); // mov [r10], dl
    code.extend([0x41, 0xff, 0xc0]); // inc r8d
    code.extend([0x48, 0x85, 0xc0]); // test rax, rax
    let back = (digit_loop as isize - (code.len() as isize + 2)) as i8;
    code.extend([0x75, back as u8]); // jne digit_loop
    if signed {
        code.extend([0x45, 0x85, 0xc9]); // test r9d, r9d
        code.extend([0x74, 10]); // je +10
        code.extend([0x49, 0xff, 0xca]); // dec r10
        code.extend([0x41, 0xc6, 0x02, 45]); // mov byte ptr [r10], '-'
        code.extend([0x41, 0xff, 0xc0]); // inc r8d
    }
    if windows {
        code.extend([0x48, 0x8b, 0x4c, 0x24, 48]); // mov rcx, [rsp+48]
        code.extend([0x4c, 0x89, 0xd2]); // mov rdx, r10
        code.extend([0x4c, 0x8d, 0x4c, 0x24, 40]); // lea r9, [rsp+40]
        code.extend([0x44, 0x89, 0x44, 0x24, 44]); // mov [rsp+44], r8d
        code.extend([0x48, 0xc7, 0x44, 0x24, 32, 0, 0, 0, 0]); // mov qword [rsp+32], 0
        emit_rel32(&mut code, &[0xff, 0x15], 0x2068); // call [rip + write_slot]
        code.extend([0x85, 0xc0]); // test eax, eax
        code.extend([0x74, 14]); // je write_failed (skips 4+4+2+2+2 = 14)
        code.extend([0x8b, 0x44, 0x24, 40]); // mov eax, [rsp+40]
        code.extend([0x3b, 0x44, 0x24, 44]); // cmp eax, [rsp+44]
        code.extend([0x75, 4]); // jne write_failed (skips 2+2 = 4)
        code.extend([0x31, 0xc9]); // xor ecx, ecx
        code.extend([0xeb, 5]); // jmp terminate (skips 5)
        code.extend([0xb9, 1, 0, 0, 0]); // write_failed: mov ecx, 1
        emit_rel32(&mut code, &[0xff, 0x15], 0x2070); // terminate: call [rip + exit_slot]
    } else {
        code.extend([0x44, 0x89, 0xc2]); // mov edx, r8d
        code.extend([0x4c, 0x89, 0xd6]); // mov rsi, r10
        code.extend([0xbf, 1, 0, 0, 0]); // mov edi, 1
        code.extend([0xb8, 1, 0, 0, 0]); // mov eax, 1 (sys_write)
        code.extend([0x0f, 0x05]); // syscall
        code.extend([0x48, 0x39, 0xd0]); // cmp rax, rdx
        code.extend([0x40, 0x0f, 0x95, 0xc7]); // setne dil
        code.extend([0x40, 0x0f, 0xb6, 0xff]); // movzx edi, dil
        code.extend([0xb8, 60, 0, 0, 0]); // mov eax, 60 (sys_exit)
        code.extend([0x0f, 0x05]); // syscall
    }
    code.extend([0x0f, 0x0b]); // ud2
    let target_len = if windows {
        WIN_ENTRY_SIZE
    } else {
        ELF_ENTRY_SIZE
    };
    assert!(code.len() <= target_len, "entry stub exceeded fixed extent");
    code.resize(target_len, 0xcc);
    code
}

pub(crate) fn literal(value: i128, rep: IntRep, windows: bool) -> Vec<u8> {
    let mut code = super::load_public_result(value, rep);
    code.push(0xc3);
    public_leaf(&code, rep.signed(), windows)
}

/// Select the immediate ADD form for a closed two-literal arithmetic block.
pub(crate) fn addition(left: u16, addends: &[u16], windows: bool) -> Vec<u8> {
    let mut code = super::load_public_result(i128::from(left), IntRep::U16);
    for n in addends {
        let [lo, hi] = n.to_le_bytes();
        code.extend([5, lo, hi, 0, 0]);
    }
    code.push(0xc3);
    public_leaf(&code, false, windows)
}
pub(crate) fn public_leaf(code: &[u8], signed: bool, windows: bool) -> Vec<u8> {
    let image = if windows { pe(signed) } else { elf(signed) };
    replace_leaf(code, windows, image)
}

pub(crate) fn unit_leaf(code: &[u8], windows: bool) -> Vec<u8> {
    let mut image = if windows { pe(false) } else { elf(false) };
    let (start, size) = if windows {
        (0x200, WIN_ENTRY_SIZE)
    } else {
        (0x1000, ELF_ENTRY_SIZE)
    };
    let mut entry = vec![0x48, 0x83, 0xec, if windows { 88 } else { 96 }, 0xe8];
    entry.extend((0x1000_i32 - 9).to_le_bytes());
    if windows {
        entry.extend([0x31, 0xc9, 0xff, 0x15]); // ExitProcess(0)
        entry.extend((0x2070_i32 - 17).to_le_bytes());
    } else {
        entry.extend([0x31, 0xff, 0xb8, 60, 0, 0, 0, 0x0f, 0x05]); // exit(0)
    }
    entry.extend([0x0f, 0x0b]);
    entry.resize(size, 0xcc);
    put(&mut image, start, &entry);
    replace_leaf(code, windows, image)
}

fn replace_leaf(code: &[u8], windows: bool, mut image: Vec<u8>) -> Vec<u8> {
    let size = code.len();
    assert!(
        (6..=super::MAX_CODE_SIZE).contains(&size),
        "public native code size out of bounds"
    );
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
fn elf(signed: bool) -> Vec<u8> {
    let stub = entry_stub(false, signed);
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
        (1, 5, 0x1000, ELF_ENTRY_SIZE as u64, 0x1000),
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
        (1, 1, 6, 0x1000, 0x1000, ELF_ENTRY_SIZE as u64),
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
    put(&mut image, 0x1000, &stub);
    image
}

fn pe(signed: bool) -> Vec<u8> {
    let stub = entry_stub(true, signed);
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
            WIN_ENTRY_SIZE as u32,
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
    put(&mut image, 0x200, &stub);
    let data = 0x600;
    for (off, v) in [
        (0, 0x3040),
        (12, 0x3080),
        (16, 0x3060),
        (0x110, 0x1000),
        (0x114, 0x1000 + WIN_ENTRY_SIZE as u32),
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
    put(&mut image, data + 0x120, &[1, 4, 1, 0, 4, 0xa2, 0, 0]); // UWOP_ALLOC_SMALL, 88 bytes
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
    let mut image = literal(i128::from(result), IntRep::U16, windows);
    let (start, size, leaf) = if windows {
        (512, WIN_ENTRY_SIZE, 1024)
    } else {
        (4096, ELF_ENTRY_SIZE, 8192)
    };
    image[start..start + size].fill(0xcc);
    image[leaf..leaf + 6].fill(0xcc);
    let mut deny = Vec::new();
    if windows {
        deny.extend([0x48, 0x83, 0xec, 88, 0xb9, 1, 0, 0, 0, 0xff, 0x15]);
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
        let source = "type SecretWord = natural where itself <= 65535 function main(input:UnseenSource<SecretWord>)->natural { bind x to UnseenSource.read(input) bind b to x == 7 return 19 }";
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
            let image = literal(0x8142, IntRep::U16, windows);
            crate::council::linked::inspect(&image, windows, 0x8142).unwrap();
            crate::council::literal::check(&image, windows, 0x8142, false).unwrap();
            let signed_zero = literal(0, IntRep::I8, windows);
            crate::council::literal::check(&signed_zero, windows, 0, true).unwrap();
        }
        let dir = std::env::temp_dir().join(format!("forge-image-{}", std::process::id()));
        crate::staging::create(&dir).unwrap();
        let path = dir.join(format!("public{}", std::env::consts::EXE_SUFFIX));
        for (n, rep) in [
            (0i128, IntRep::U8),
            (9, IntRep::U8),
            (10, IntRep::U8),
            (10000, IntRep::U16),
            (i128::from(u16::MAX), IntRep::U16),
            (i128::from(u64::MAX), IntRep::U64),
            (-1, IntRep::I8),
            (-100, IntRep::I8),
            (i128::from(i64::MIN), IntRep::I64),
            (i128::from(i64::MAX), IntRep::I64),
        ] {
            fs::write(&path, literal(n, rep, cfg!(windows))).unwrap();
            #[cfg(unix)]
            {
                use std::os::unix::fs::PermissionsExt;
                fs::set_permissions(&path, fs::Permissions::from_mode(0o700)).unwrap();
            }
            let run = Command::new(&path).output().unwrap();
            assert!(run.status.success(), "{:?} for {n}", run.status);
            assert_eq!(run.stdout, format!("{n}\n").as_bytes(), "for {n}");
        }
        fs::remove_dir_all(dir).unwrap();
    }
}
