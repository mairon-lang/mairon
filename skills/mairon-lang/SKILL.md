---
name: mairon-lang
description: Write, review, and check Mairon .mai programs with Forge. Use when authoring refinement types and functions or diagnosing a rejected Mairon program.
---

# Write checked Mairon

Use `forge build main.mai` to build a new sibling executable and `forge verify <executable>` to check its embedded Inscription offline. On Windows x64 and Linux x86-64, pure public programs can use locals, calls, comparisons and both conditional arms. A public entry takes no arguments, returns `u16` and prints that value as a decimal line. A `closed-public-machine-verified` receipt covers the closed entry and universal symbolic validation of every compiled x86-64 native function (with real `CALL`/`RET` and Microsoft x64 / System V AMD64 ABI frames) across all permitted inputs. Standalone replay also checks recorded parameter and return refinements in every recorded function and checks arithmetic for all permitted inputs. Direct guards such as `if n != 0` can establish a safe divisor. Use `forge verify <executable> --source main.mai` to check supported public source projects against artifact evidence. For recorded semantic programs, supply the original module contents, including comments and whitespace. The receipt lists module snapshots and, for recorded semantic programs, independent interval coverage. For refined parameters, use arguments whose bounds Council can derive from literals, parameters, immutable bindings, direct guards and checked arithmetic. Call exported functions through a direct import in the calling module. For a single-module hosted read-and-discard entry, `forge verify <executable> --source main.mai` checks acquisition, protected lifetime steps and the public literal return against the artifact. Trusted Rust hosts use `mairon_host::ReadDiscardGrant` for this operation. Mairon code still acquires through `UnseenSource.read`. Rebuild older public semantic-program artifacts for current standalone verification. Choose a new output path with `-o` when needed.

Unused arithmetic and call results still require safe operands and satisfied argument refinements. A `closed-public-program` receipt covers a constant-evaluated entry and its literal-result executable. For builds that select constant evaluation because of a native encoding limit or unsupported encoding, `forge --json build` reports the reason under `constant_evaluation`.

Use single quotes to escape a keyword as a name, such as `'shadow'`. `myself` and `itself` are reserved even when quoted. Use `bind name to expression` for immutable locals and `start name at expression` for mutable locals. `to` and `at` also work as ordinary names.

Wrap a public `u16` or `bool` with `Unseen(value)`. A comparison with either operand protected yields `Unseen<bool>`. Keep the result protected. Passing, binding, or returning a secret moves it. Keep secret values out of guards and public calculations.

```mairon
function acquire(input: UnseenSource<u16>) -> Unseen<u16> { return UnseenSource.read(input) }
function matches(key: Unseen<u16>, candidate: u16) -> Unseen<bool> { return key == candidate }
function preserve(key: Unseen<u16>) -> Unseen<u16> { return key }
function wrap(value: u16) -> Unseen<u16> { return preserve(Unseen(value)) }
```

For a hosted native entry, consume the input once. After acquisition you may move the live protected binding or compare it with a public literal of the same kind. Comparisons may nest if each compares the protected operand with one literal. End with a public integer literal. The protected result is discarded. Direct launch exits with an error. A trusted host supplies the designated input and authorized executable identity.

```mairon
function main(input: UnseenSource<u16>) -> u16 {
    bind credential to UnseenSource.read(input)
    bind differs to (credential == 7) == false
    return 0
}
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

An immutable local can hold an arithmetic expression or a call result. Use a public `bool` expression as the guard. Use `true` and `false` as Boolean literals. Compare integers directly, and use `==` or `!=` for Booleans. Forge carries the condition into the true arm and its inverse into the false arm, including through immutable aliases.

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

Read [the grammar](references/grammar.md) for supported argument forms and capability names. Use checked code by default. Forge rejects `shadow` and `Shadow` unless the operator supplies a project approval file matching a snapshot authorized by the toolchain distributor. Use trusted returns only under an existing approval and verify the assumption against the intended contract. The hosted credential path verifies and clears its protected page. Operations that need a live secret-dependent register result remain unsupported.
A declared refinement must admit at least one value of its underlying u16 type.

Forge checks the resolved call graph across modules. The current finite computation subset admits acyclic calls with a maximum static depth of 64 functions. Persistent execution and recursive termination proofs remain planned.
`forge --json check file.mai` emits a verification record on stdout on success, including trusted sites, source digests and static call bounds. On failure it emits JSON diagnostics on stderr. Source errors include path, one-based line and column, byte offset and width, message and help. Use the exit status to decide whether verification succeeded.

To recheck just the call bounds, save the successful JSON record and run `forge verify-calls file.mai record.json` against the same source paths. Report this outcome as verification of source call bounds. Use the full checker for types, refinements, effects and ownership.

Council checks that the resolved program matches admitted source and replays resource moves, loans, effects, authority, and return provenance. In `forge --json check`, `numeric_replay.proved` lists independently checked arithmetic and refinements, including supported exact quotients such as `(n * 2) / 2` after `n * 2` fits. `forge_checked` lists obligations covered by the mandatory Forge checks, with Z3 trusted where used. `trusted_returns` lists approved assumptions. Native publication requires separate Council verification.

Use `forge verify-intervals file.mai record.json` to replay the straight-line arithmetic and return-refinement evidence. Inspect `interval_evidence.proved` and `uncovered` before reporting coverage. Return intervals assume the function's parameter contracts. The `listed-intervals-verified` outcome applies only to the listed claims. Use `forge check` for full source validity.
Forge also bounds total function invocations from each possible entry to one million. The static upper bound counts repeated calls and conservatively includes both arms of conditionals. It measures function invocations, not wall-clock time or memory.
`forge --json build file.mai -o program` emits one unsigned JSON build record on success. Its module list uses zero-based import targets. Keep the record alongside the executable when tracking build inputs.

In JSON errors, use the code and category to identify the failed check. The optional details object carries expected and actual types for contract errors or concrete operands for failing arithmetic. Solver containment requires Windows or supported Linux. A missing containment backend prevents solver-backed checking.

On success, `return_flows` reports each function's result confidentiality and possible dependence on arguments, external state, and trusted return refinements. A public result can still depend on external state. Range validation establishes only the checked predicate.
`forge --json check` reports `verified` or `verified-with-trusted-assumptions` on stdout and lists the trusted sites. Report that distinction when presenting results. Compilation budgets apply across the project. Every expression literal must fit u16 even in an unreachable arm.
