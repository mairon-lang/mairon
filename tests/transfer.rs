#![cfg(all(target_arch = "x86_64", any(windows, target_os = "linux")))]
#[path = "../src/council/transfer.rs"]
mod transfer;
include!("host_context/assembly.rs");

unsafe extern "C" {
    static probe_restored: u8;
    static probe_stored: u8;
    static probe_in_slot: u8;
    static probe_loaded: u8;
    static probe_reloaded: u8;
    static probe_cleared: u8;
}

#[test]
fn council_checks_linked_transfer_and_every_lifetime_boundary() {
    // The probe brackets each instruction with a labeled INT3. Strip only
    // those observer bytes; all intervening linked bytes go to the rule.
    let labels = [
        &raw const probe_restored,
        &raw const probe_stored,
        &raw const probe_in_slot,
        &raw const probe_loaded,
        &raw const probe_reloaded,
        &raw const probe_cleared,
    ];
    let mut bytes = vec![];
    for pair in labels.windows(2) {
        let width = (pair[1] as usize).checked_sub(pair[0] as usize).unwrap();
        assert!((2..=16).contains(&width));
        // SAFETY: labels bound contiguous readable .text from the linked fixture.
        let fragment = unsafe { std::slice::from_raw_parts(pair[0], width) };
        assert_eq!(fragment[0], 0xcc);
        bytes.extend_from_slice(&fragment[1..]);
    }
    let evidence = [(0, 1), (3, 3), (8, 2), (11, 3), (18, 1), (23, 0)];
    assert!(transfer::check(&bytes, &evidence));
    for i in 0..bytes.len() {
        for bit in 0..8 {
            bytes[i] ^= 1 << bit;
            assert!(!transfer::check(&bytes, &evidence));
            bytes[i] ^= 1 << bit;
        }
        assert!(!transfer::check(&bytes[..i], &evidence));
    }
    for i in 0..evidence.len() {
        for mask in 0..=u8::MAX {
            if mask != evidence[i].1 {
                let mut bad = evidence;
                bad[i].1 = mask;
                assert!(!transfer::check(&bytes, &bad));
            }
        }
        let mut bad = evidence;
        bad[i].0 += 1;
        assert!(!transfer::check(&bytes, &bad));
        assert!(!transfer::check(&bytes, &evidence[..i]));
    }
    bytes.push(0x90);
    assert!(!transfer::check(&bytes, &evidence));
}
