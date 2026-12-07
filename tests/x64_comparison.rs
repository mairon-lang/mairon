//! Exercise the modeled x86-64 fragment on public fixtures only. There is
//! deliberately no host capability or application entry point in this test.
#![cfg(all(target_arch = "x86_64", any(windows, target_os = "linux")))]

#[test]
fn snapshots_of_public_fixtures_at_comparison_boundaries() {
    // PUSHFQ immediately follows each prefix so the observer cannot change
    // arithmetic flags before recording them.
    macro_rules! snapshot {
        ($prefix:expr, $left:expr, $right:expr) => {{
            let (mut a, mut c, mut d) = (u64::MAX, $left, $right);
            let flags: u64;
            // SAFETY: these fixed prefixes use only the declared registers
            // and flags. PUSHFQ/POP restores the stack pointer.
            unsafe {
                core::arch::asm!(
                    "cmp ecx, ecx", $prefix, "pushfq", "pop {flags}",
                    flags = out(reg) flags,
                    inout("rax") a, inout("rcx") c, inout("rdx") d,
                );
            }
            (a, c, d, flags & 0x8d5)
        }};
    }

    macro_rules! check_boundaries {
        ($condition:literal, $bit:expr, $left:ident, $right:ident, $cmp_flags:ident) => {{
            let bit = u64::from($bit);
            let partial = !0xff_u64 | bit;
            macro_rules! after_setcc {
                ($suffix:literal) => {
                    snapshot!(
                        concat!("cmp ecx, edx\n", $condition, " al", $suffix),
                        $left,
                        $right
                    )
                };
            }
            let captured = [
                snapshot!("", $left, $right),
                snapshot!("cmp ecx, edx", $left, $right),
                after_setcc!(""),
                after_setcc!("\nmovzx eax, al"),
                after_setcc!("\nmovzx eax, al\nmov ecx, 0"),
                after_setcc!("\nmovzx eax, al\nmov ecx, 0\nmov edx, 0"),
                after_setcc!("\nmovzx eax, al\nmov ecx, 0\nmov edx, 0\ncmp ecx, ecx"),
                after_setcc!("\nmovzx eax, al\nmov ecx, 0\nmov edx, 0\ncmp ecx, ecx\nmov eax, 0"),
            ];
            assert_eq!(
                captured,
                [
                    (u64::MAX, $left, $right, 0x44),
                    (u64::MAX, $left, $right, $cmp_flags),
                    (partial, $left, $right, $cmp_flags),
                    (bit, $left, $right, $cmp_flags),
                    (bit, 0, $right, $cmp_flags),
                    (bit, 0, 0, $cmp_flags),
                    (bit, 0, 0, 0x44),
                    (0, 0, 0, 0x44),
                ]
            );
        }};
    }

    // Exercise equality, unsigned borrow, nibble borrow and low-byte parity.
    for (left, right, cmp_flags) in [
        (0u64, 0u64, 0x44),
        (0, 1, 0x95),
        (1, 0, 0),
        (16, 1, 0x14),
        (u16::MAX as u64, 0, 0x04),
    ] {
        check_boundaries!("setb", left < right, left, right, cmp_flags);
        check_boundaries!("setae", left >= right, left, right, cmp_flags);
        check_boundaries!("sete", left == right, left, right, cmp_flags);
        check_boundaries!("setne", left != right, left, right, cmp_flags);
        check_boundaries!("setbe", left <= right, left, right, cmp_flags);
        check_boundaries!("seta", left > right, left, right, cmp_flags);
    }
}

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
