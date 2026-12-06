/* Standalone x86-64 OS delivery regression. Run once with 0 and once with 1.
   The handler inspects only its own public fixture and exits immediately. */
#define _GNU_SOURCE
#include <stdint.h>
#include <signal.h>
#include <stdlib.h>

extern void probe_compare(unsigned input);
extern const char probe_breakpoint[];
static volatile sig_atomic_t expected;

static int matches(uint64_t a, uint64_t c, uint64_t d, uint64_t flags) {
    return a == (unsigned)expected && c == 0 && d == 0 && (flags & 0x8d5) == 0x44;
}

#ifdef _WIN32
#include <windows.h>
static LONG inspect(EXCEPTION_POINTERS *event) {
    const EXCEPTION_RECORD *record = event->ExceptionRecord;
    const CONTEXT *s = event->ContextRecord;
    if (record->ExceptionCode != EXCEPTION_BREAKPOINT ||
        record->ExceptionAddress != (const void *)probe_breakpoint)
        return EXCEPTION_CONTINUE_SEARCH;
    ExitProcess(matches(s->Rax, s->Rcx, s->Rdx, s->EFlags) ? 0 : 1);
}
#else
#include <ucontext.h>
#include <unistd.h>
static void inspect(int number, siginfo_t *info, void *context) {
    const greg_t *r = ((const ucontext_t *)context)->uc_mcontext.gregs;
    (void)info;
    /* Linux resumes at the byte after INT3. */
    _exit(number == SIGTRAP && (uintptr_t)r[REG_RIP] == (uintptr_t)probe_breakpoint + 1 &&
          matches(r[REG_RAX], r[REG_RCX], r[REG_RDX], r[REG_EFL]) ? 0 : 1);
}
#endif

int main(int argc, char **argv) {
    if (argc != 2 || (argv[1][0] != '0' && argv[1][0] != '1') || argv[1][1])
        return 2;
    expected = argv[1][0] - '0';
#ifdef _WIN32
    __try {
        probe_compare((unsigned)expected);
    } __except(inspect(GetExceptionInformation())) {}
#else
    struct sigaction action = {0};
    action.sa_sigaction = inspect;
    action.sa_flags = SA_SIGINFO;
    if (sigemptyset(&action.sa_mask) || sigaction(SIGTRAP, &action, NULL))
        return 2;
    probe_compare((unsigned)expected);
#endif
    return 3;
}
