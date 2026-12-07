// Receive one public input (0 or 1) using the platform C ABI. Compute
// 0 < input, clear operands and flags, then interrupt before clearing EAX.
#[cfg(windows)]
core::arch::global_asm!(
    ".text",
    ".globl probe_compare",
    "probe_compare:",
    "mov r8, rdx",
    "mov edx, ecx",
    "jmp probe_body"
);
#[cfg(target_os = "linux")]
core::arch::global_asm!(
    ".text",
    ".globl probe_compare",
    "probe_compare:",
    "mov r8, rsi",
    "mov edx, edi",
    "mov edi, 0",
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
    ".globl probe_restored",
    "probe_restored:",
    "int3",
    "mov dword ptr [r8], eax",
    ".globl probe_stored",
    "probe_stored:",
    "int3",
    "mov eax, 0",
    ".globl probe_in_slot",
    "probe_in_slot:",
    "int3",
    "mov eax, dword ptr [r8]",
    ".globl probe_loaded",
    "probe_loaded:",
    "int3",
    "mov dword ptr [r8], 0",
    ".globl probe_reloaded",
    "probe_reloaded:",
    "int3",
    "mov eax, 0",
    ".globl probe_cleared",
    "probe_cleared:",
    "int3",
    "ret",
);

// Separate public fixture called by the outer handler. A single trap saves
// the supplied Boolean again. Return its restored EAX to the outer handler.
#[cfg(windows)]
core::arch::global_asm!(".text", ".globl probe_nested", "probe_nested:", "mov eax, ecx", "mov ecx, 0", "jmp probe_inner");
#[cfg(target_os = "linux")]
core::arch::global_asm!(".text", ".globl probe_nested", "probe_nested:", "mov eax, edi", "mov edi, 0", "jmp probe_inner");
core::arch::global_asm!(".text", ".globl probe_inner", "probe_inner:", "int3", "ret");
