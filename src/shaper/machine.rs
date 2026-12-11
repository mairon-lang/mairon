//! Machine forms for the current x86-64 subset. Public results and
//! protected storage have disjoint representations. The only operation on
//! the owned page is a whole-region destructive overwrite.

/// Encoded indices in the integer register file. These registers carry
/// public addresses and extents; no register is allocated to a payload.
#[derive(Clone, Copy)]
#[repr(u8)]
enum Register {
    Rcx = 1,
    Rdx = 2,
    Rsi = 6,
    Rdi = 7,
}

pub(super) struct LockedPage {
    address: Register,
    extent: Register,
}

impl LockedPage {
    /// Consume the storage obligation. The admitted host guarantees that
    /// extent is positive, the address is writable and the range cannot wrap.
    fn destroy(self, code: &mut Vec<u8>) {
        let start = code.len();
        let pointer = self.address as u8;
        let size = self.extent as u8;
        code.extend([0xc6, pointer, 0]); // MOV byte [pointer], 0
        code.extend([0x48, 0xff, 0xc0 | pointer]); // INC pointer
        code.extend([0x48, 0xff, 0xc8 | size]); // DEC size
        let next = code.len() + 2;
        let displacement =
            i8::try_from(start as isize - next as isize).expect("fixed wipe loop fits rel8");
        code.extend([0x75, displacement as u8]);
    }
}

impl LockedPage {
    pub(super) fn parameter(windows: bool) -> Self {
        let (address, extent) = if windows {
            (Register::Rcx, Register::Rdx)
        } else {
            (Register::Rdi, Register::Rsi)
        };
        Self { address, extent }
    }
    pub(super) fn destroy_and_return(self, result: u16) -> (Vec<u8>, [u8; 4]) {
        let mut code = Vec::with_capacity(17);
        let (pointer, extent) = (self.address as u8, self.extent as u8);
        self.destroy(&mut code);
        let end = code.len() as u8;
        code.extend(super::load_public_result(
            i128::from(result),
            crate::check::native::IntRep::U16,
        ));
        let ret = code.len() as u8;
        code.push(0xc3);
        (code, [pointer, extent, end, ret])
    }
}
