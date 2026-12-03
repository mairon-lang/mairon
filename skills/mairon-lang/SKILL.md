---
name: mairon-lang
description: Write, review, and check Mairon .mai programs with Forge. Use when authoring refinement types and functions or diagnosing a rejected Mairon program.
---

# Write checked Mairon

Use `forge build main.mai -o program.exe` for the native pure integer subset. The entry file needs `function main() -> u16`. The executable prints that value as a decimal line. Build requires the distributor-pinned Rust compiler, sysroot, linker and SDK library directories. Report an integrity failure to the toolchain distributor. Use a new output path.

Use single quotes to escape a keyword as a name, such as `'shadow'`. `myself` and `itself` are reserved even when quoted. Use `bind name to expression` for immutable locals and `start name at expression` for mutable locals. `to` and `at` also work as ordinary names.

Wrap a public `u16` with `Unseen(value)`. Pass or return it as `Unseen<u16>` or `Secret<u16>`. Passing, binding, or returning a secret moves it. Keep secret values out of guards and public calculations.

```mairon
function preserve(key: Unseen<u16>) -> Secret<u16> { return key }
function wrap(value: u16) -> Unseen<u16> { return preserve(Unseen(value)) }
```

Use `import helper` to load a sibling `helper.mai`. Declare callable exports with `export function` and call them as `helper.run()`. Run `forge check` on the entry file to check the full import graph. The caller needs every capability declared in the imported function's signature.

Pass a host-issued authority for one file as `permit: show FileRead`. Application code can borrow and delegate this authority. Forge has no issuer or runtime file operations yet. Use the built-in `FileHandle` for opened files. Handle both outcomes of `Disk.open`. Close or transfer the handle on each success path. The failure arm receives no handle. Both operations require `! {Disk}` and are checked statically.

```mairon
function inspect(file: show FileHandle) -> u16 { return 1 }
function probe(permit: show FileRead) -> u16 ! {Disk} {
    if bind file to Disk.open(permit) {
        bind status to inspect(show file)
        Disk.close(file)
        return status
    } else {
        return 0
    }
}
```

An immutable local can hold an arithmetic expression or a call result. A guard compares an integer name with a decimal literal. Forge carries the condition into the true arm and its inverse into the false arm, including through immutable aliases.

```mairon
function divide_or_zero(amount: u16, divisor: u16) -> u16 {
    bind d to divisor
    if d == 0 {
        return 0
    } else {
        return amount / divisor
    }
}
```

Both arms must finish with a return or another complete conditional. Binding a resource moves it immediately. Each return path must transfer the remaining owner.

Declare opaque handles with `linear resource`. Pass `show s` to a `show Socket` parameter for shared access during a call. Pass `lend s` to a `lend Socket` parameter for exclusive access. To lend an owned handle, first move it into a mutable local using `start`. A `lend` parameter can be reborrowed directly for a nested call. Passing a bare exclusive reference moves it. Each owned resource must still be transferred exactly once on each return path.

```mairon
linear resource Socket
function inspect(s: show Socket) -> u16 { return 1 }
function forward(s: Socket) -> Socket {
    bind status to inspect(show s)
    return s
}
```

Use arithmetic, parentheses, and nested calls in bindings, returns, and call arguments. Each intermediate must fit `u16`, even when the final result would fit. Forge checks every input allowed by their types for overflow, underflow, zero divisors, and the declared result refinement. For example, this bound leaves room for the increment:

```mairon
type Incrementable = u16 where itself < 65535
function increment(n: Incrementable) -> u16 { bind next to n + 1 return next }
```

Refinement checking requires the Z3 installation pinned by the Forge distributor at compiler build time. If Z3 is unavailable or cannot decide a query, report the failed verification and fix the solver setup before claiming proof. Lexing and parsing work independently.

Save source in a `.mai` file. Run `forge check path/to/file.mai` after editing it. From a Forge source checkout, use `cargo run --offline -- check path/to/file.mai`. For syntax problems, `forge lex` prints tokens and `forge parse` prints the syntax tree. Both take the same file argument. A successful `check` verifies the entry file and its reachable modules.

```mairon
type Port = u16 where itself >= 1 && itself <= 65535
type RegisteredPort = u16 where itself >= 1024 && itself <= 49151

function https_port() -> Port { return 443 }
function as_port(port: RegisteredPort) -> Port { return port }
```

In `as_port`, every input admitted by `RegisteredPort` satisfies `Port`. Changing the parameter to `u16` admits zero. Forge then reports `port = 0` as a counterexample. Use that value to identify the missing guarantee. Preserve the requested contract. Narrow a parameter only when callers really are required to supply a validated value.

Keep functions pure by omitting the effect list whenever they can do their work within that contract.

```mairon
function configured_port() -> u16 ! {Env} { return 443 }
function service_port() -> u16 ! {Env} { return configured_port() }
```

The literal in this example stands in for a configuration value. Forge checks the declared contracts even when a body uses fewer permissions. Removing `! {Env}` from `service_port` makes its call fail verification.

Read [the grammar](references/grammar.md) for supported argument forms and capability names. Use checked code by default. Forge rejects `shadow` and `Shadow` unless the operator supplies a project approval file matching a snapshot authorized by the toolchain distributor. Use trusted returns only under an existing approval and verify the assumption against the intended contract. Constant-time operations and zeroization remain planned.
A declared refinement must admit at least one value of its underlying u16 type.

Forge checks the resolved call graph across modules. The current finite computation subset admits acyclic calls with a maximum static depth of 64 functions. Persistent execution and recursive termination proofs remain planned.
`forge --json check file.mai` emits JSON diagnostics on stderr. Source errors include path, one-based line and column, byte offset and width, message and help. Use the exit status to decide whether verification succeeded.
Forge also bounds total function invocations from each possible entry to one million. The static upper bound counts repeated calls and conservatively includes both arms of conditionals. It measures function invocations, not wall-clock time or memory.
`forge --json build file.mai -o program` emits one unsigned JSON build record on success. Its module list uses zero-based import targets. Keep the record alongside the executable when tracking build inputs.

In JSON errors, use the code and category to identify the failed check. The optional details object carries expected and actual types for contract errors or concrete operands for failing arithmetic. Solver containment requires Windows or supported Linux. A missing containment backend prevents solver-backed checking.
`forge --json check` reports `verified` or `verified-with-trusted-assumptions` on stdout and lists the trusted sites. Report that distinction when presenting results. Compilation budgets apply across the project. Every expression literal must fit u16 even in an unreachable arm.
