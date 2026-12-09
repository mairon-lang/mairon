# Saved comparison context on x86-64

The public fixture compares zero with its input, clears the operands and resets the arithmetic flags. The continuation stores the Boolean in a four-byte test slot, clears EAX, reloads the slot into EAX, clears the slot and finally clears EAX. Seven breakpoints check the register state, flags and slot across the transfer, including the two boundaries where both locations hold the Boolean. A nonzero initial slot marker detects a missing store even for a false result.

With only the public input argument, each invocation runs three times. Leaving the delivered RAX alone preserves the Boolean. Clearing it before the store changes a true result to false. Clearing it after the store preserves the later reload. The fixture uses ordinary memory and public inputs. The modeled security argument assumes an exclusively owned protected slot at a fixed public address.

An optional second argument from 0 through 6 selects a stop at which to abandon the operation. For example, `probe 1 2` and `probe 1 4` exercise the two stops with a true result in both locations. The handler first validates the live state, clears the fixture slot and the RAX field in its delivered frame, reads both back, then exits without resuming. Run each stop in a fresh process for both public inputs. This checks only those two writable locations.

Use `n2` or `n4` as the second argument to inject one nested breakpoint at a boundary where RAX and the slot both carry the public Boolean. The outer handler calls a fixture that deliberately puts the same bit into RAX again. The outer and nested probes check that the original argument register (RCX on Windows, RDI on Linux) is zero in the delivered frame. The inner handler clears its own saved RAX and resumes. The outer handler verifies that the fixture returned zero while its own saved RAX and the slot still hold the original bit, then clears both and exits. Run both stops with inputs 0 and 1.

The Cargo integration test `cargo test --test transfer` checks the same linked assembly against the Council fragment rule and mutates both the bytes and the location claims. Run the following standalone delivery commands from this directory. Use a temporary build directory for the outputs. A zero exit status from **each** invocation means its context matched. Run outside a debugger so the process receives the breakpoint.

**Linux x86-64 with glibc**

```sh
d=$(mktemp -d)
rustc --edition 2021 --emit=obj -C panic=abort comparison.rs -o "$d/fixture.o" &&
cc -Wall -Wextra -Werror -O2 delivery.c "$d/fixture.o" -o "$d/probe" &&
"$d/probe" 0 && "$d/probe" 1
```

**Windows x64 Native Tools Command Prompt**

```bat
set "probe_dir=%TEMP%\mairon-context-%RANDOM%-%RANDOM%"
mkdir "%probe_dir%" && rustc --edition 2021 --emit=obj -C panic=abort comparison.rs -o "%probe_dir%\fixture.obj" && cl /std:c11 /nologo /W4 /WX /O2 delivery.c "%probe_dir%\fixture.obj" /Fo"%probe_dir%\delivery.obj" /Fe:"%probe_dir%\probe.exe" && "%probe_dir%\probe.exe" 0 && "%probe_dir%\probe.exe" 1
```

The Windows probe registers its thread stack for WER exclusion and checks that the delivered CONTEXT fits entirely within that range. The Linux probe disables process dumpability and checks the setting before signal delivery. Both probes still observe the saved Boolean in their own handler. It cannot establish coverage of arbitrary nesting, scheduling, dumps, termination or erasure of other saved contexts. The fixture has no credential source and grants no native admission.

## Production admission for live comparisons

A qualified dedicated worker must account for every secret-bearing register, flag and storage location at each interruptible instruction boundary. Resumption must preserve the correct state through nested interruptions. Cancellation, faults and teardown must establish destruction of the final live state and every saved copy, including OS-managed contexts and copies used for debugging or crash reporting. The currently tested local stack exclusion and process dumpability controls cover only the paths above.

Council also needs processor-specific evidence that the actual instruction sequence and storage accesses meet the observation model for operand-dependent timing and speculative execution. The worker must establish that it is running on a covered processor and OS configuration before acquisition. Passing the fixture is evidence about its observed contexts only. The existing host interfaces admit read-and-discard and leave live comparisons disabled.
