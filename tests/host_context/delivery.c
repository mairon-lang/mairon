/* Standalone x86-64 OS delivery regression. Run once with 0 and once with 1.
   The handler resumes only the fixed breakpoints of its public fixture. */
#define _GNU_SOURCE
#include <stdint.h>
#include <signal.h>
#include <stdlib.h>

extern void probe_compare(unsigned input, volatile sig_atomic_t *slot);
extern const char probe_breakpoint[], probe_restored[], probe_stored[], probe_in_slot[],
                  probe_loaded[], probe_reloaded[], probe_cleared[];
enum { KEEP_FRAME, CLEAR_BEFORE_STORE, CLEAR_AFTER_STORE };
static volatile sig_atomic_t expected, observed, mode;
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
static LONG inspect(EXCEPTION_POINTERS *event) {
    const EXCEPTION_RECORD *record = event->ExceptionRecord;
    CONTEXT *s = event->ContextRecord;
    if (record->ExceptionCode != EXCEPTION_BREAKPOINT)
        return EXCEPTION_CONTINUE_SEARCH;
    uintptr_t start = (uintptr_t)s;
    int in_stack = start >= stack_low && start < stack_high && sizeof(*s) <= stack_high - start;
    if (!in_stack || s->Rip != (uintptr_t)record->ExceptionAddress ||
        !matches(s->Rip, s->Rax, s->Rcx, s->Rdx, s->EFlags))
        ExitProcess(1);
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
    greg_t *r = ((ucontext_t *)context)->uc_mcontext.gregs;
    (void)info;
    /* Linux resumes at the byte after INT3. */
    if (number != SIGTRAP || !matches((uintptr_t)r[REG_RIP] - 1,
        r[REG_RAX], r[REG_RCX], r[REG_RDX], r[REG_EFL]))
        _exit(1);
    if (should_clear())
        r[REG_RAX] = 0;
    ++observed;
}
#endif

int main(int argc, char **argv) {
    if (argc != 2 || (argv[1][0] != '0' && argv[1][0] != '1') || argv[1][1])
        return 2;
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
    action.sa_flags = SA_SIGINFO;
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
        if (observed != 7 || slot != 0)
            return 3;
    }
    return 0;
}
