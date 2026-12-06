# Saved comparison context on x86-64

The public fixture compares zero with its input, clears the operands and resets the arithmetic flags. The continuation stores the Boolean in a four-byte test slot, clears EAX, reloads the slot into EAX, clears the slot and finally clears EAX. Seven breakpoints check the register state, flags and slot across the transfer, including the two boundaries where both locations hold the Boolean. A nonzero initial slot marker detects a missing store even for a false result.

Each invocation runs three times. Leaving the delivered RAX alone preserves the Boolean. Clearing it before the store changes a true result to false. Clearing it after the store preserves the later reload. The fixture uses ordinary memory and public inputs. The modeled security argument assumes an exclusively owned protected slot at a fixed public address.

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

The Windows probe registers its thread stack for WER exclusion and checks that the delivered CONTEXT fits entirely within that range. The Linux probe disables process dumpability and checks the setting before signal delivery. Both probes still observe the saved Boolean in their own handler. It cannot establish how the host handles nested delivery, scheduling, dumps, termination or erasure of saved contexts. It has no credential source and grants no native admission.
