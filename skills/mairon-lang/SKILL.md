---
name: mairon-lang
description: Write, review, and check Mairon .mai programs with Forge. Use when authoring refinement types and functions or diagnosing a rejected Mairon program.
---

# Write checked Mairon

Refinement checking requires the local Z3 executable on PATH or an absolute path supplied through `MAIRON_Z3`. If Z3 is unavailable or cannot decide a query, report the failed verification and fix the solver setup before claiming proof. Lexing and parsing work independently.

Save source in a `.mai` file. Run `forge check path/to/file.mai` after editing it. From a Forge source checkout, use `cargo run --offline -- check path/to/file.mai`. For syntax problems, `forge lex` prints tokens and `forge parse` prints the syntax tree. Both take the same file argument. A successful `check` verifies the supported subset in that file.

```mairon
type Port = u16 where self >= 1 && self <= 65535
type RegisteredPort = u16 where self >= 1024 && self <= 49151

fn https_port() -> Port { return 443 }
fn as_port(port: RegisteredPort) -> Port { return port }
```

In `as_port`, every input admitted by `RegisteredPort` satisfies `Port`. Changing the parameter to `u16` admits zero. Forge then reports `port = 0` as a counterexample. Use that value to identify the missing guarantee. Preserve the requested contract. Narrow a parameter only when callers really are required to supply a validated value.

Functions may return a direct call to another function in the file. The caller must declare every capability in the callee's signature. Keep functions pure by omitting the effect list whenever they can do their work within that contract.

```mairon
fn configured_port() -> u16 ! {Env} { return 443 }
fn service_port() -> u16 ! {Env} { return configured_port() }
```

The literal in this example stands in for a configuration value. Forge checks the declared contracts even when a body uses fewer permissions. Removing `! {Env}` from `service_port` makes its call fail verification.

Read [the grammar](references/grammar.md) for supported argument forms and capability names. The prototype has no callable standard library or code generator. Secret types, ownership checks, and trusted `shadow` blocks remain planned.
