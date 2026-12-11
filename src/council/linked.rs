use super::check_word;

type Result<T> = std::result::Result<T, &'static str>;

// The enclosing binary and its startup / caller remain bootstrap code. This
// recognizer checks the file-backed body of one section in the host format.
struct Image<'a>(&'a [u8]);

impl<'a> Image<'a> {
    fn bytes(&self, at: usize, n: usize) -> Result<&'a [u8]> {
        self.0
            .get(at..at.checked_add(n).ok_or("offset overflow")?)
            .ok_or("truncated executable")
    }
    fn u16(&self, at: usize) -> Result<usize> {
        Ok(u16::from_le_bytes(self.bytes(at, 2)?.try_into().unwrap()) as usize)
    }
    fn u32(&self, at: usize) -> Result<usize> {
        Ok(u32::from_le_bytes(self.bytes(at, 4)?.try_into().unwrap()) as usize)
    }
    fn u64(&self, at: usize) -> Result<usize> {
        usize::try_from(u64::from_le_bytes(self.bytes(at, 8)?.try_into().unwrap()))
            .map_err(|_| "offset too large")
    }
    fn table(
        &self,
        offset: usize,
        count: usize,
        size: usize,
    ) -> Result<std::slice::ChunksExact<'a, u8>> {
        Ok(self
            .bytes(
                offset,
                count.checked_mul(size).ok_or("table size overflow")?,
            )?
            .chunks_exact(size))
    }
}

fn pe_leaf(img: &Image) -> Result<usize> {
    if img.bytes(0, 2)? != b"MZ" {
        return Err("expected PE image");
    }
    let pe = img.u32(0x3c)?;
    let hdr = Image(img.0.get(pe..).ok_or("invalid PE offset")?);
    if hdr.bytes(0, 4)? != b"PE\0\0" || hdr.u16(4)? != 0x8664 || hdr.u16(24)? != 0x20b {
        return Err("expected x64 PE32+");
    }
    let optional = hdr.u16(20)?;
    if optional < 112 {
        return Err("truncated PE optional header");
    }
    let sections = hdr.table(24 + optional, hdr.u16(6)?, 40)?;
    let mut found = None;
    for section in sections.clone().map(Image) {
        img.bytes(section.u32(20)?, section.u32(16)?)?;
        if section.bytes(0, 8)? == b".maiword" {
            if found.is_some()
                || section.u32(8)? != 6
                || section.u32(16)? < 6
                || section.u32(36)? != 0x60000020
            {
                return Err("ambiguous or invalid PE result section");
            }
            let raw = section.u32(20)?;
            img.bytes(raw, section.u32(16)?)?;
            found = Some((raw, section.u32(12)?));
        }
    }
    let (offset, address) = found.ok_or("missing PE result section")?;
    if offset < hdr.u32(24 + 60)? || address < hdr.u32(24 + 60)? {
        return Err("PE result overlaps headers");
    }
    for section in sections.map(Image) {
        if section.bytes(0, 8)? != b".maiword"
            && (overlap(offset, 6, section.u32(20)?, section.u32(16)?)?
                || overlap(
                    address,
                    6,
                    section.u32(12)?,
                    section.u32(8)?.max(section.u32(16)?),
                )?)
        {
            return Err("overlapping PE result section");
        }
    }
    Ok(offset)
}

fn overlap(a: usize, n: usize, b: usize, m: usize) -> Result<bool> {
    let end = b.checked_add(m).ok_or("invalid image range")?;
    Ok(m != 0 && a < end && b < a.checked_add(n).ok_or("invalid result range")?)
}

fn elf_leaf(img: &Image) -> Result<usize> {
    if img.bytes(0, 7)? != b"\x7fELF\x02\x01\x01"
        || !matches!(img.u16(16)?, 2 | 3)
        || img.u16(18)? != 62
        || img.u16(54)? != 56
        || img.u16(58)? != 64
    {
        return Err("expected x86-64 ELF executable");
    }
    let sections = img.table(img.u64(40)?, img.u16(60)?, 64)?;
    let names = Image(
        sections
            .clone()
            .nth(img.u16(62)?)
            .ok_or("invalid ELF names index")?,
    );
    if names.u32(4)? != 3 {
        return Err("invalid ELF names table");
    }
    let names = img.bytes(names.u64(24)?, names.u64(32)?)?;
    let mut found = None;
    for section in sections.map(Image) {
        if names
            .get(section.u32(0)?..)
            .ok_or("invalid ELF name")?
            .starts_with(b".maiword\0")
        {
            if found.is_some()
                || section.u32(4)? != 1
                || section.u64(8)? != 6
                || section.u64(32)? != 6
            {
                return Err("ambiguous or invalid ELF result section");
            }
            found = Some((section.u64(24)?, section.u64(16)?));
        }
    }
    let (offset, address) = found.ok_or("missing ELF result section")?;
    let mut mapped = false;
    for seg in img.table(img.u64(32)?, img.u16(56)?, 56)?.map(Image) {
        if seg.u32(0)? != 1 {
            continue;
        }
        let base = seg.u64(16)?;
        let file = seg.u64(8)?;
        let filesz = seg.u64(32)?;
        let memsz = seg.u64(40)?;
        img.bytes(file, filesz)?;
        if overlap(address, 6, base, memsz)? || overlap(offset, 6, file, filesz)? {
            let delta = address.checked_sub(base).ok_or("overlapping ELF mapping")?;
            if mapped
                || seg.u32(4)? != 5
                || offset.checked_sub(file) != Some(delta)
                || filesz > memsz
                || delta.checked_add(6).is_none_or(|end| end > filesz)
            {
                return Err("invalid ELF result mapping");
            }
            img.bytes(file, filesz)?;
            mapped = true;
        }
    }
    if !mapped {
        return Err("unmapped ELF result");
    }
    Ok(offset)
}

pub(crate) fn inspect(image: &[u8], pe: bool, expected: i128) -> Result<usize> {
    let img = Image(image);
    let at = if pe { pe_leaf(&img)? } else { elf_leaf(&img)? };
    let body = img.bytes(at, 6)?;
    check_word(expected, &body[..5])
        .map_err(|_| "linked instruction differs from literal evidence")?;
    if body[5] != 0xc3 {
        return Err("linked result must return");
    }
    Ok(at)
}

#[cfg(test)]
pub(crate) fn check(image: &[u8], word: &super::CheckedWord) -> Result<usize> {
    inspect(image, cfg!(windows), word.value())
}
