# Saved comparison context on x86-64

This standalone probe delivers a breakpoint after an unsigned comparison has cleared both operands and the arithmetic flags still hold the result of comparing zero with zero. Only RAX among the modeled registers holds the Boolean. The process handles its own breakpoint and checks the address, RAX, RCX, RDX and the six arithmetic flags. Each invocation exits from the handler. The two public inputs exercise opposite results.

Run these commands from this directory. Use a temporary build directory for the outputs. A zero exit status from **each** invocation means its context matched. Run outside a debugger so the process receives the breakpoint.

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
mkdir "%probe_dir%" && rustc --edition 2021 --emit=obj -C panic=abort comparison.rs -o "%probe_dir%\fixture.obj" && cl /nologo /W4 /WX /O2 delivery.c "%probe_dir%\fixture.obj" /Fo"%probe_dir%\delivery.obj" /Fe:"%probe_dir%\probe.exe" && "%probe_dir%\probe.exe" 0 && "%probe_dir%\probe.exe" 1
```

The probe exercises ordinary user-mode exception or signal delivery on the executing host. It cannot establish how the host handles nested delivery, scheduling, dumps, termination or erasure of saved contexts. It has no credential source and grants no native admission.
