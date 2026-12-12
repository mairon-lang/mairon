// Independent recognizer for the *entire* fixed literal executable. No
// emitter, section-name search for executable code, or generator-supplied
// offsets. The variable code regions are consumed instruction by instruction below.
pub fn check(image: &[u8], windows: bool, value: i128, signed: bool) -> Result<(), String> {
    let shape = super::layout::check(image, windows, false)?;
    let (start, size, leaf) = (shape.start, shape.size, shape.leaf);
    if super::linked::inspect(image, windows, value)? != leaf {
        return Err("unexpected native result mapping".into());
    }
    let mut r = Code {
        bytes: &image[start..start + size],
        pc: 0,
    };
    if windows {
        r.take(&[0x48, 0x83, 0xec, 88])?; // stack frame plus Win64 shadow space
        r.take(&[0xb9, 0xf5, 0xff, 0xff, 0xff])?; // STD_OUTPUT_HANDLE
        r.relative(&[0xff, 0x15], 0x2060)?; // kernel32!GetStdHandle via IAT
        r.take(&[0x48, 0x89, 0x44, 0x24, 48])?; // save handle outside shadow space
    } else {
        r.take(&[0x48, 0x83, 0xec, 96])?; // maintain 16-byte call alignment
    }
    r.relative(&[0xe8], 0x1000)?; // only callee: checked result leaf
    r.take(&[0x4c, 0x8d, 0x54, 0x24, 79])?; // r10 = &frame[79]
    r.take(&[0x41, 0xc6, 0x02, 10])?; // final LF
    r.take(&[0x41, 0xbb, 10, 0, 0, 0])?; // r11d = divisor 10
    r.take(&[0x41, 0xb8, 1, 0, 0, 0])?; // r8d = length
    if signed {
        r.take(&[0x45, 0x31, 0xc9])?; // xor r9d, r9d
        r.take(&[0x48, 0x85, 0xc0])?; // test rax, rax
        let nonneg_target = r.pc + 2 + 6;
        r.short(0x79, nonneg_target)?; // jns +6
        r.take(&[0x48, 0xf7, 0xd8])?; // neg rax
        r.take(&[0x41, 0xff, 0xc1])?; // inc r9d
    }
    let digit = r.pc;
    r.take(&[0x31, 0xd2])?; // edx = 0
    r.take(&[0x49, 0xf7, 0xf3])?; // div r11 (64-bit unsigned)
    r.take(&[0x80, 0xc2, 48])?; // ASCII digit
    r.take(&[0x49, 0xff, 0xca])?; // --r10
    r.take(&[0x41, 0x88, 0x12])?; // store dl at r10
    r.take(&[0x41, 0xff, 0xc0])?; // ++r8d
    r.take(&[0x48, 0x85, 0xc0])?; // test rax, rax
    r.short(0x75, digit)?;
    if signed {
        r.take(&[0x45, 0x85, 0xc9])?; // test r9d, r9d
        let skip_minus = r.pc + 2 + 10;
        r.short(0x74, skip_minus)?; // je +10
        r.take(&[0x49, 0xff, 0xca])?; // --r10
        r.take(&[0x41, 0xc6, 0x02, 45])?; // '-'
        r.take(&[0x41, 0xff, 0xc0])?; // ++r8d
    }
    if windows {
        r.take(&[0x48, 0x8b, 0x4c, 0x24, 48])?; // handle
        r.take(&[0x4c, 0x89, 0xd2])?; // buffer
        r.take(&[0x4c, 0x8d, 0x4c, 0x24, 40])?; // &bytes_written
        r.take(&[0x44, 0x89, 0x44, 0x24, 44])?; // save requested length
        r.take(&[0x48, 0xc7, 0x44, 0x24, 32, 0, 0, 0, 0])?; // null overlapped
        r.relative(&[0xff, 0x15], 0x2068)?; // kernel32!WriteFile
        r.take(&[0x85, 0xc0])?;
        let fail_target = r.pc + 2 + 14;
        r.short(0x74, fail_target)?; // failure path
        r.take(&[0x8b, 0x44, 0x24, 40])?;
        r.take(&[0x3b, 0x44, 0x24, 44])?;
        r.short(0x75, fail_target)?; // short write
        r.take(&[0x31, 0xc9])?;
        let term_target = r.pc + 2 + 5;
        r.short(0xeb, term_target)?;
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
    r.finish()
}

pub(super) fn check_unit(image: &[u8], windows: bool) -> Result<(), String> {
    let shape = super::layout::check(image, windows, false)?;
    let mut r = Code {
        bytes: &image[shape.start..shape.start + shape.size],
        pc: 0,
    };
    r.take(&[0x48, 0x83, 0xec, if windows { 88 } else { 96 }])?;
    r.relative(&[0xe8], 0x1000)?; // the validated unit entry
    if windows {
        r.take(&[0x31, 0xc9])?;
        r.relative(&[0xff, 0x15], 0x2070)?; // ExitProcess(0)
    } else {
        r.take(&[0x31, 0xff, 0xb8, 60, 0, 0, 0, 0x0f, 0x05])?; // exit(0)
    }
    r.finish()
}

struct Code<'a> {
    bytes: &'a [u8],
    pc: usize,
}
impl Code<'_> {
    fn finish(mut self) -> Result<(), String> {
        self.take(&[0x0f, 0x0b])?; // a returning termination interface traps
        if self.bytes[self.pc..].iter().any(|&b| b != 0xcc) {
            return Err("trailing native instructions".into());
        }
        Ok(())
    }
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
