//! Exercise the modeled x86-64 fragment on public fixtures only. There is
//! deliberately no host capability or application entry point in this test.
#![cfg(all(target_arch = "x86_64", any(windows, target_os = "linux")))]

fn compare_and_clear<const CONDITION: u8>(left: u16, right: u16) -> (u64, u64, u64, u64, u64) {
    let (result, flags, accumulator, lhs, rhs): (u64, u64, u64, u64, u64);
    // SAFETY: straight-line integer operations and a balanced PUSHFQ/POP
    // pair. Outputs are full registers. The two observer instructions
    // capture the protected intermediate and flags only for public fixtures.
    unsafe {
        core::arch::asm!(
            ".byte 57,209,15,{condition},192,15,182,192",
            ".byte 185,0,0,0,0,186,0,0,0,0,57,201",
            "mov r9, rax",
            ".byte 184,0,0,0,0",
            "pushfq",
            "pop r8",
            condition = const CONDITION,
            inout("rax") u64::MAX => accumulator,
            inout("rcx") u64::from(left) => lhs,
            inout("rdx") u64::from(right) => rhs,
            out("r8") flags, out("r9") result,
        );
    }
    (result, flags, accumulator, lhs, rhs)
}

#[test]
fn materialized_public_fixtures_match_relations_and_clear_registers_and_flags() {
    // CF, PF, AF, ZF, SF, OF. Subtracting zero from zero leaves PF and ZF set.
    const ARITHMETIC_FLAGS: u64 = 0x8d5;
    for left in 0..=u16::MAX {
        for right in [
            0,
            left.saturating_sub(1),
            left,
            left.saturating_add(1),
            u16::MAX,
        ] {
            for (actual, expected) in [
                (compare_and_clear::<146>(left, right), left < right),
                (compare_and_clear::<147>(left, right), left >= right),
                (compare_and_clear::<148>(left, right), left == right),
                (compare_and_clear::<149>(left, right), left != right),
                (compare_and_clear::<150>(left, right), left <= right),
                (compare_and_clear::<151>(left, right), left > right),
            ] {
                let (bit, flags, a, c, d) = actual;
                assert_eq!(
                    (bit, flags & ARITHMETIC_FLAGS, a, c, d),
                    (u64::from(expected), 0x44, 0, 0, 0)
                );
            }
        }
    }
}
