/* Reference startup for literal-result executables. Assemble in 64-bit x86
   mode. The code is position independent. The Shaper layout supplies the
   Windows import slots and the checked result leaf at the fixed offsets.
   Rebuild a reference blob with cc -c entry.S -o entry.o (add -D_WIN64
   for PE), then objcopy -O binary -j .text entry.o <elf.bin or pe.bin>.
   Changes also require review of the independent startup recognizer. */
.intel_syntax noprefix
.text
.global entry
entry:
#ifdef _WIN64
    sub rsp, 72
    mov ecx, -11
    call QWORD PTR [rip + stdout_slot]
    mov [rsp+48], rax
#else
    sub rsp, 80
#endif
    call result_leaf
    lea r10, [rsp+63]
    mov BYTE PTR [r10], 10
    mov r11d, 10
    mov r8d, 1
decimal_digit:
    xor edx, edx
    div r11d
    add dl, 48
    dec r10
    mov [r10], dl
    inc r8d
    test eax, eax
    jne decimal_digit
#ifdef _WIN64
    mov rcx, [rsp+48]
    mov rdx, r10
    lea r9, [rsp+40]
    mov [rsp+44], r8d
    mov QWORD PTR [rsp+32], 0
    call QWORD PTR [rip + write_slot]
    test eax, eax
    je write_failed
    mov eax, [rsp+40]
    cmp eax, [rsp+44]
    jne write_failed
    xor ecx, ecx
    jmp terminate
write_failed:
    mov ecx, 1
terminate:
    call QWORD PTR [rip + exit_slot]
#else
    mov edx, r8d
    mov rsi, r10
    mov edi, 1
    mov eax, 1
    syscall
    cmp rax, rdx
    setne dil
    movzx edi, dil
    mov eax, 60
    syscall
#endif
    ud2
/* Section-relative runtime addresses used by both the image writer and
   the verifier. These symbols do not occupy space in the runtime. */
.set result_leaf, entry + 0x1000
#ifdef _WIN64
.set stdout_slot, entry + 0x2060
.set write_slot, entry + 0x2068
.set exit_slot, entry + 0x2070
#endif