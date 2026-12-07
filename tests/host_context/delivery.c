/* Standalone x86-64 OS delivery regression. Run once with 0 and once with 1.
   The handler resumes only the fixed breakpoints of its public fixture. */
#define _GNU_SOURCE
#include <stdint.h>
#include <signal.h>
#include <stdlib.h>

extern void probe_compare(unsigned input, volatile sig_atomic_t *slot);
extern unsigned probe_nested(unsigned input);
extern const char probe_inner[];
extern const char probe_breakpoint[], probe_restored[], probe_stored[], probe_in_slot[],
                  probe_loaded[], probe_reloaded[], probe_cleared[];
enum { KEEP_FRAME, CLEAR_BEFORE_STORE, CLEAR_AFTER_STORE };
static volatile sig_atomic_t expected, observed, mode;
static volatile sig_atomic_t abandon_at = -1;
static volatile sig_atomic_t nested, inner_seen;
static volatile sig_atomic_t slot;
_Static_assert(sizeof(slot) == 4, "fixture uses dword memory operations");

static int matches(uintptr_t site, uint64_t a, uint64_t c, uint64_t d, uint64_t flags) {
    static const char *const sites[] = {probe_breakpoint, probe_restored, probe_stored,
        probe_in_slot, probe_loaded, probe_reloaded, probe_cleared};
    int step = observed;
    if (step < 0 || step >= 7 || site != (uintptr_t)sites[step])
        return 0;
    unsigned live = mode == CLEAR_BEFORE_STORE ? 0u : (unsigned)expected;
    unsigned want = step == 0 ? (unsigned)expected : (step == 3 || step == 6 ? 0u : live);
    int want_slot = step < 2 ? 17 : (step <= 4 ? (int)live : 0);
    return a == want && slot == want_slot && c == 0 && d == 0 && (flags & 0x8d5) == 0x44;
}
static int should_clear(void) {
    return (observed == 0 && mode == CLEAR_BEFORE_STORE) ||
           (observed == 2 && mode == CLEAR_AFTER_STORE);
}

#ifdef _WIN32
#include <windows.h>
#include <werapi.h>
static ULONG_PTR stack_low, stack_high;
static LONG inspect_inner(EXCEPTION_POINTERS *event) {
    volatile CONTEXT *s = event->ContextRecord;
    if (event->ExceptionRecord->ExceptionCode != EXCEPTION_BREAKPOINT ||
        event->ExceptionRecord->ExceptionAddress != (const void *)probe_inner)
        return EXCEPTION_CONTINUE_SEARCH;
    if (inner_seen || observed != abandon_at || s->Rip != (uintptr_t)probe_inner ||
        s->Rax != (unsigned)expected || s->Rcx != 0)
        ExitProcess(1);
    s->Rax = 0;
    inner_seen = 1;
    ++s->Rip;
    return EXCEPTION_CONTINUE_EXECUTION;
}
static unsigned run_inner(void) {
    __try { return probe_nested((unsigned)expected); }
    __except(inspect_inner(GetExceptionInformation())) { return 2; }
}
static LONG inspect(EXCEPTION_POINTERS *event) {
    const EXCEPTION_RECORD *record = event->ExceptionRecord;
    volatile CONTEXT *s = event->ContextRecord;
    if (record->ExceptionCode != EXCEPTION_BREAKPOINT)
        return EXCEPTION_CONTINUE_SEARCH;
    uintptr_t start = (uintptr_t)s;
    int in_stack = start >= stack_low && start < stack_high && sizeof(*s) <= stack_high - start;
    if (!in_stack || s->Rip != (uintptr_t)record->ExceptionAddress ||
        !matches(s->Rip, s->Rax, s->Rcx, s->Rdx, s->EFlags))
        ExitProcess(1);
    if (observed == abandon_at) {
        if (nested && (run_inner() != 0 || !inner_seen || s->Rax != (unsigned)expected ||
                       slot != expected))
            ExitProcess(1);
        slot = 0;
        s->Rax = 0;
        ExitProcess(slot == 0 && s->Rax == 0 ? 0 : 1);
    }
    if (should_clear())
        s->Rax = 0;
    ++observed;
    ++s->Rip; /* Skip this verified one-byte INT3 for Windows resumption. */
    return EXCEPTION_CONTINUE_EXECUTION;
}
#else
#include <ucontext.h>
#include <unistd.h>
#include <sys/prctl.h>
static void inspect(int number, siginfo_t *info, void *context) {
    volatile greg_t *r = ((ucontext_t *)context)->uc_mcontext.gregs;
    (void)info;
    if (number == SIGTRAP && nested && (uintptr_t)r[REG_RIP] == (uintptr_t)probe_inner + 1) {
        if (inner_seen || observed != abandon_at || r[REG_RAX] != expected || r[REG_RDI] != 0)
            _exit(1);
        r[REG_RAX] = 0;
        inner_seen = 1;
        return;
    }
    /* Linux resumes at the byte after INT3. */
    if (number != SIGTRAP || r[REG_RDI] != 0 || !matches((uintptr_t)r[REG_RIP] - 1,
        r[REG_RAX], r[REG_RCX], r[REG_RDX], r[REG_EFL]))
        _exit(1);
    if (observed == abandon_at) {
        if (nested && (probe_nested((unsigned)expected) != 0 || !inner_seen ||
                       r[REG_RAX] != expected || slot != expected))
            _exit(1);
        slot = 0;
        r[REG_RAX] = 0;
        _exit(slot == 0 && r[REG_RAX] == 0 ? 0 : 1);
    }
    if (should_clear())
        r[REG_RAX] = 0;
    ++observed;
}
#endif

int main(int argc, char **argv) {
    if ((argc != 2 && argc != 3) || (argv[1][0] != '0' && argv[1][0] != '1') || argv[1][1])
        return 2;
    if (argc == 3) {
        const char *stop = argv[2];
        if (*stop == 'n') {
            ++stop;
            nested = 1;
        }
        if (*stop < '0' || *stop > '6' || stop[1])
            return 2;
        abandon_at = *stop - '0';
        if (nested && abandon_at != 2 && abandon_at != 4)
            return 2;
    }
    expected = argv[1][0] - '0';
#ifdef _WIN32
    GetCurrentThreadStackLimits(&stack_low, &stack_high);
    if (!stack_low || stack_high <= stack_low || stack_high - stack_low > UINT32_MAX ||
        WerRegisterExcludedMemoryBlock((const void *)stack_low, (DWORD)(stack_high - stack_low)) != S_OK)
        return 2;
#else
    if (prctl(PR_SET_DUMPABLE, 0L, 0L, 0L, 0L) ||
        prctl(PR_GET_DUMPABLE, 0L, 0L, 0L, 0L) != 0)
        return 2;
    struct sigaction action = {0};
    action.sa_sigaction = inspect;
    action.sa_flags = SA_SIGINFO | (nested ? SA_NODEFER : 0);
    if (sigemptyset(&action.sa_mask) || sigaction(SIGTRAP, &action, NULL))
        return 2;
#endif
    for (mode = KEEP_FRAME; mode <= CLEAR_AFTER_STORE; ++mode) {
        observed = 0;
        slot = 17; /* Distinguish writing zero from skipping a store. */
#ifdef _WIN32
        __try {
            probe_compare((unsigned)expected, &slot);
        } __except(inspect(GetExceptionInformation())) { return 1; }
#else
        probe_compare((unsigned)expected, &slot);
#endif
        if (abandon_at >= 0 || observed != 7 || slot != 0)
            return 3;
    }
    return 0;
}
