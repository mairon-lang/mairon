// Independent recognizer for the *entire* fixed literal executable. No
// emitter, section-name search for executable code, or generator-supplied
// offsets. The layout whitelist includes all loader metadata and padding.
// The variable code regions are consumed instruction by instruction below.
pub fn check(image: &[u8], windows: bool, value: u16) -> Result<(), String> {
    let shape = super::layout::check(image, windows, false)?;
    let (start, size, leaf) = (shape.start, shape.size, shape.leaf);
    if super::linked::inspect(image, windows, value)? != leaf {
        return Err("unexpected native result mapping".into());
    }
    // PE image base is relocatable. All following addresses are relative to
    // entry. The ELF LOADs use the same relative entry and leaf addresses.
    let mut r = Code {
        bytes: &image[start..start + size],
        pc: 0,
    };
    if windows {
        r.take(&[0x48, 0x83, 0xec, 72])?; // stack frame plus Win64 shadow space
        r.take(&[0xb9, 0xf5, 0xff, 0xff, 0xff])?; // STD_OUTPUT_HANDLE
        r.relative(&[0xff, 0x15], 0x2060)?; // kernel32!GetStdHandle via IAT
        r.take(&[0x48, 0x89, 0x44, 0x24, 48])?; // save handle outside shadow space
    } else {
        r.take(&[0x48, 0x83, 0xec, 80])?; // maintain 16-byte call alignment
    }
    r.relative(&[0xe8], 0x1000)?; // only callee: checked MOV EAX,word; RET
    r.take(&[0x4c, 0x8d, 0x54, 0x24, 63])?; // r10 = &frame[63]
    r.take(&[0x41, 0xc6, 0x02, 10])?; // final LF
    r.take(&[0x41, 0xbb, 10, 0, 0, 0])?; // r11d = divisor
    r.take(&[0x41, 0xb8, 1, 0, 0, 0])?; // r8d = length
    let digit = r.pc;
    r.take(&[0x31, 0xd2])?; // edx = 0
    r.take(&[0x41, 0xf7, 0xf3])?; // eax = quotient, edx = remainder
    r.take(&[0x80, 0xc2, 48])?; // ASCII digit
    r.take(&[0x49, 0xff, 0xca])?; // --r10
    r.take(&[0x41, 0x88, 0x12])?; // store dl at r10
    r.take(&[0x41, 0xff, 0xc0])?; // ++r8d
    r.take(&[0x85, 0xc0])?; // test quotient
    r.short(0x75, digit)?;
    if windows {
        r.take(&[0x48, 0x8b, 0x4c, 0x24, 48])?; // handle
        r.take(&[0x4c, 0x89, 0xd2])?; // buffer
        r.take(&[0x4c, 0x8d, 0x4c, 0x24, 40])?; // &bytes_written
        r.take(&[0x44, 0x89, 0x44, 0x24, 44])?; // save requested length
        r.take(&[0x48, 0xc7, 0x44, 0x24, 32, 0, 0, 0, 0])?; // null overlapped
        r.relative(&[0xff, 0x15], 0x2068)?; // kernel32!WriteFile
        r.take(&[0x85, 0xc0])?;
        r.short(0x74, 118)?; // failure path
        r.take(&[0x8b, 0x44, 0x24, 40])?;
        r.take(&[0x3b, 0x44, 0x24, 44])?;
        r.short(0x75, 118)?; // short write
        r.take(&[0x31, 0xc9])?;
        r.short(0xeb, 123)?;
        r.take(&[0xb9, 1, 0, 0, 0])?; // error exit
        r.relative(&[0xff, 0x15], 0x2070)?; // kernel32!ExitProcess
    } else {
        r.take(&[0x44, 0x89, 0xc2])?; // count
        r.take(&[0x4c, 0x89, 0xd6])?; // buffer
        r.take(&[0xbf, 1, 0, 0, 0])?; // stdout
        r.take(&[0xb8, 1, 0, 0, 0])?;
        r.take(&[0x0f, 0x05])?; // write
        r.take(&[0x48, 0x39, 0xd0])?;
        r.take(&[0x40, 0x0f, 0x95, 0xc7])?;
        r.take(&[0x40, 0x0f, 0xb6, 0xff])?; // status = written != count
        r.take(&[0xb8, 60, 0, 0, 0])?;
        r.take(&[0x0f, 0x05])?; // exit
    }
    r.take(&[0x0f, 0x0b])?; // a returning termination interface traps
    if r.pc != size {
        return Err("trailing native instructions".into());
    }
    Ok(())
}

struct Code<'a> {
    bytes: &'a [u8],
    pc: usize,
}
impl Code<'_> {
    fn take(&mut self, expected: &[u8]) -> Result<(), String> {
        if !self.bytes[self.pc..].starts_with(expected) {
            return Err(format!("unexpected startup instruction at {}", self.pc));
        }
        self.pc += expected.len();
        Ok(())
    }
    fn relative(&mut self, op: &[u8], target: usize) -> Result<(), String> {
        self.take(op)?;
        let bytes = self
            .bytes
            .get(self.pc..self.pc + 4)
            .ok_or("truncated call displacement")?;
        self.pc += 4;
        if self
            .pc
            .checked_add_signed(i32::from_le_bytes(bytes.try_into().unwrap()) as isize)
            != Some(target)
        {
            return Err("invalid native call target".into());
        }
        Ok(())
    }
    fn short(&mut self, op: u8, target: usize) -> Result<(), String> {
        self.take(&[op])?;
        let delta = *self.bytes.get(self.pc).ok_or("truncated branch")? as i8;
        self.pc += 1;
        if self.pc.checked_add_signed(delta as isize) != Some(target) {
            return Err("invalid native branch target".into());
        }
        Ok(())
    }
}
