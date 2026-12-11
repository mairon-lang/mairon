//! Recognize the complete fixed loader surface shared by both entry rules.
use sha2::{Digest, Sha256};
pub(crate) struct Layout {
    pub start: usize,
    pub size: usize,
    pub leaf: usize,
}
pub(crate) fn check(image: &[u8], windows: bool, hosted: bool) -> Result<Layout, String> {
    let (length, start, leaf, size, layout) = if windows {
        (
            2048,
            512,
            1024,
            131,
            "de941d66241527a84a54ef13051d9d3584815be854b579945eb44918c63b75ff",
        )
    } else {
        (
            8198,
            4096,
            8192,
            89,
            "37514423db5f018ae9b64d7378d18024ecdac40d4915d4492830856daf8172ae",
        )
    };
    if image.len() != length {
        return Err("unsupported native image extent".into());
    }
    check_loader(image, windows)?;
    let mut metadata = image.to_vec();
    if windows && hosted {
        // Only the 17-byte OS denial stub has a stack allocation. The
        // separately callable hosted leaf has no unwind frame.
        if metadata[0x714..0x718] != 0x1011_u32.to_le_bytes() {
            return Err("invalid hosted unwind extent".into());
        }
        metadata[0x714..0x718].copy_from_slice(&0x1083_u32.to_le_bytes());
    }
    metadata[start..start + size].fill(0);
    metadata[leaf..leaf + 6].fill(0);
    if format!("{:x}", Sha256::digest(&metadata)) != layout {
        return Err("unsupported native loader or import layout".into());
    }
    Ok(Layout { start, size, leaf })
}
// The layout digest closes the set of tolerated headers, auxiliary directories,
// reserved fields and padding. Decode the fields that establish execution and
// call destinations explicitly, independently of that identity check.
fn check_loader(image: &[u8], windows: bool) -> Result<(), String> {
    let d = |at: usize| u32::from_le_bytes(image[at..at + 4].try_into().unwrap());
    let q = |at: usize| u64::from_le_bytes(image[at..at + 8].try_into().unwrap());
    // Caller has established the exact format-specific extent.
    if windows {
        let optional = 0x98;
        if d(60) != 0x80
            || &image[0x80..0x84] != b"PE\0\0"
            || d(optional + 16) != 0x1000
            || d(optional + 32) != 4096
            || d(optional + 36) != 512
            || d(optional + 56) != 0x4000
        {
            return Err("unsupported PE entry or mapping".into());
        }
        if q(optional + 72) != 0x10_0000 || q(optional + 80) != 0x1000 {
            return Err("unsupported PE stack reserve or commit".into());
        }
        let sections = optional + 240;
        for (i, (rva, raw, size, permissions)) in [
            (0x1000, 512, 131, 0x60000020),
            (0x2000, 1024, 6, 0x60000020),
            (0x3000, 1536, 332, 0x40000040),
        ]
        .into_iter()
        .enumerate()
        {
            let h = sections + 40 * i;
            if (d(h + 12), d(h + 20), d(h + 8), d(h + 36)) != (rva, raw, size, permissions)
                || d(h + 16) != 512
            {
                return Err("unsupported PE section mapping".into());
            }
        }
        if d(optional + 120) != 0x3000
            || d(optional + 124) != 40
            || (d(0x600), d(0x60c), d(0x610)) != (0x3040, 0x3080, 0x3060)
            || &image[0x680..0x68d] != b"KERNEL32.dll\0"
        {
            return Err("unexpected PE imports".into());
        }
        for (i, (name, rva)) in [
            (b"GetStdHandle\0".as_slice(), 0x30a0),
            (b"WriteFile\0".as_slice(), 0x30b0),
            (b"ExitProcess\0".as_slice(), 0x30c0),
        ]
        .into_iter()
        .enumerate()
        {
            let at = (rva - 0x3000) as usize + 0x602;
            if q(0x640 + i * 8) != rva
                || q(0x660 + i * 8) != rva
                || &image[at..at + name.len()] != name
            {
                return Err("invalid runtime import binding".into());
            }
        }
    } else {
        if q(24) != 0x1000 || q(32) != 64 || image[56..58] != 4u16.to_le_bytes() {
            return Err("invalid ELF entry or program-header table".into());
        }
        for (i, (kind, flags, offset, size)) in [
            (1, 4, 0, 768),
            (1, 5, 4096, 89),
            (1, 5, 8192, 6),
            (0x6474e551, 6, 0, 0),
        ]
        .into_iter()
        .enumerate()
        {
            let h = 64 + i * 56;
            if (d(h), d(h + 4), q(h + 8), q(h + 16), q(h + 32), q(h + 40))
                != (kind, flags, offset, offset, size, size)
            {
                return Err("unexpected ELF mapping or stack permissions".into());
            }
        }
    }
    Ok(())
}
