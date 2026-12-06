//! Machine forms for the current x86-64 subset. Public results and
//! protected storage have disjoint representations. The only operation on
//! the owned page is a whole-region destructive overwrite.
use crate::check::native::CredentialEntry;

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

struct LockedPage {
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

/// A hosted leaf cannot be constructed from public result bytes alone.
/// Protected moves reuse this same page; discarded total comparisons
/// require no register or stack allocation for the derived Boolean.
pub(super) struct HostedLeaf<'a> {
    source: &'a CredentialEntry,
    input: LockedPage,
}
impl<'a> HostedLeaf<'a> {
    pub(super) fn lower(source: &'a CredentialEntry, windows: bool) -> Self {
        let (address, extent) = if windows {
            (Register::Rcx, Register::Rdx)
        } else {
            (Register::Rdi, Register::Rsi)
        };
        Self {
            source,
            input: LockedPage { address, extent },
        }
    }
    pub(super) fn encode(self) -> (Vec<u8>, [u8; 4]) {
        let mut code = Vec::with_capacity(17);
        let pointer = self.input.address as u8;
        let extent = self.input.extent as u8;
        self.input.destroy(&mut code);
        let wipe_end = u8::try_from(code.len()).expect("fixed hosted leaf fits u8");
        code.extend(super::load_public_result(self.source.result()));
        let return_offset = u8::try_from(code.len()).expect("fixed hosted leaf fits u8");
        code.push(0xc3);
        (code, [pointer, extent, wipe_end, return_offset])
    }
}
