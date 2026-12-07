use crate::ProtectedWord;

#[path = "../../../src/council/transfer.rs"]
mod transfer;

// Move the native C ABI arguments into the fragment's checked registers.
#[cfg(windows)]
core::arch::global_asm!(
    ".text",
    ".globl mairon_fixture_transfer",
    "mairon_fixture_transfer:",
    "mov eax, ecx",
    "mov ecx, 0"
);
#[cfg(target_os = "linux")]
core::arch::global_asm!(
    ".text",
    ".globl mairon_fixture_transfer",
    "mairon_fixture_transfer:",
    "mov eax, edi",
    "mov edi, 0",
    "mov r8, rdx"
);

core::arch::global_asm!(
    ".text",
    "mov dword ptr [r8], eax",
    "mov eax, 0",
    "mov eax, dword ptr [r8]",
    "mov dword ptr [r8], 0",
    "mov eax, 0",
    "ret",
    ".globl mairon_fixture_transfer_end",
    "mairon_fixture_transfer_end:",
);
unsafe extern "C" {
    fn mairon_fixture_transfer(bit: u32, unused: usize, slot: *mut u8) -> u32;
    static mairon_fixture_transfer_end: u8;
}

#[test]
fn checked_transfer_uses_an_exclusive_protected_slot() {
    let start = mairon_fixture_transfer as *const u8;
    let end = &raw const mairon_fixture_transfer_end;
    let prefix: &[u8] = if cfg!(windows) {
        &[0x89, 0xc8, 0xb9, 0, 0, 0, 0]
    } else {
        &[0x89, 0xf8, 0xbf, 0, 0, 0, 0, 0x49, 0x89, 0xd0]
    };
    let length = prefix.len() + 23 + 1;
    assert_eq!((end as usize).checked_sub(start as usize), Some(length));
    // SAFETY: the labels delimit this fixed, readable linked text section.
    let code = unsafe { std::slice::from_raw_parts(start, length) };
    let body = code
        .strip_prefix(prefix)
        .unwrap()
        .strip_suffix(&[0xc3])
        .unwrap();
    assert!(transfer::check(
        body,
        &[(0, 1), (3, 3), (8, 2), (11, 3), (18, 1), (23, 0)]
    ));

    let mut owner = ProtectedWord::allocate().unwrap();
    assert!(owner.slot::<0>().is_err());
    assert!(owner.slot::<{ 1024 * 1024 }>().is_err());
    for bit in [0, 1] {
        owner.slot::<8>().unwrap().fill(0xa5);
        let slot = owner.slot::<4>().unwrap();
        // SAFETY: the entire callable leaf was just checked. R8 receives
        // the address of four live, exclusively borrowed writable bytes.
        let result = unsafe { mairon_fixture_transfer(bit, 0, slot.as_mut_ptr()) };
        assert_eq!(result, 0);
        assert_eq!(
            *owner.slot::<8>().unwrap(),
            [0, 0, 0, 0, 0xa5, 0xa5, 0xa5, 0xa5]
        );
    }
    owner.finish().unwrap();
}
