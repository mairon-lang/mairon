//! Standalone public fixture linked into the host delivery probe.
#![no_std]
#![crate_type = "lib"]

// Receive one public input (0 or 1) using the platform C ABI. Compute
// 0 < input, clear operands and flags, then interrupt before clearing EAX.
#[cfg(windows)]
core::arch::global_asm!(
    ".text",
    ".globl probe_compare",
    "probe_compare:",
    "mov edx, ecx",
    "jmp probe_body"
);
#[cfg(target_os = "linux")]
core::arch::global_asm!(
    ".text",
    ".globl probe_compare",
    "probe_compare:",
    "mov edx, edi",
    "jmp probe_body"
);

core::arch::global_asm!(
    ".text",
    "probe_body:",
    "xor ecx, ecx",
    "cmp ecx, edx",
    "setb al",
    "movzx eax, al",
    "mov ecx, 0",
    "mov edx, 0",
    "cmp ecx, ecx",
    ".globl probe_breakpoint",
    "probe_breakpoint:",
    "int3",
    "mov eax, 0",
    "ret",
);
