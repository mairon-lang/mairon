---
name: mairon-lang
description: Write, review, and check Mairon .mai programs with Forge. Use when authoring refinement types and functions or diagnosing a rejected Mairon program.
---

# Write checked Mairon

Mairon's ordinary whole-number types are `natural` (nonnegative mathematical integers) and `integer` (signed mathematical integers, including negative values). Neither has a fixed machine width; public fixed-width types such as `u16` or `i64` do not exist. Express meaningful mathematical bounds in `where` clauses (joined with `&&`). Every executable whole-number parameter requires finite mathematical bounds, while return bounds and intermediate widths are inferred automatically. Shaper infers compact 8/16/32/64-bit signed or unsigned native representations and widens intermediates automatically when needed. Mixed arithmetic between `natural` and `integer` is rejected; nonnegative literals adapt to their expected family while negative literals belong to `integer`. Division (`/`) and remainder (`%`) use Euclidean semantics (`a = b * q + r`, `0 <= r < abs(b)`).

Use `forge build main.mai` to build a new sibling executable and `forge verify <executable>` to check its embedded Inscription offline. On Windows x64 and Linux x86-64, pure public programs can use locals, calls, comparisons, negation, arithmetic, and both conditional arms. A public entry `main()` takes no arguments, returns a bounded `natural` or `integer` (fitting 64-bit native representation), and prints that value as a decimal line. A `closed-public-machine-verified` receipt covers the closed entry and universal symbolic validation of every compiled x86-64 native function (with real `CALL`/`RET` and Microsoft x64 / System V AMD64 ABI frames) across all permitted inputs. Standalone replay also checks recorded parameter and return refinements, inferred representations, and Euclidean arithmetic for all permitted inputs. Direct guards such as `if n != 0` can establish a safe divisor. Use `forge verify <executable> --source main.mai` to check supported public source projects against artifact evidence.

Use single quotes to escape a keyword as a name, such as `'shadow'` or `'set'`. `myself` and `itself` are reserved even when quoted. `to` and `at` also work as ordinary names.

Use `bind name to expression` to capture a value in an immutable local. Use `start name at expression` for an initialized mutable local, and `set name to expression` to replace its current value. The right-hand side can use the current value of the target. An optional `: type` after the binding name describes a public scalar contract. Forge checks every assignment against the binding's original type, including every predicate of a named refinement. It infers fresh finite bounds as values change and selects the machine widths.

```mairon
type Percentage = natural where itself <= 100
function main() -> natural {
    start progress: Percentage at 80
    bind previous: natural to progress
    set progress to progress + 10
    return progress - previous
}
```

Use `set` only with available mutable public whole numbers or Booleans. Resource handles and protected values retain their ownership and confidentiality rules. Each terminal branch has its own state. A guard about an old value can still justify an operation on an immutable snapshot, while a later assignment has its own proof obligations.

Wrap a public `natural`, `integer`, or `bool` with `Unseen(value)`. A comparison with either operand protected yields `Unseen<bool>`. Keep the result protected. Passing, binding, or returning a secret moves it. Keep secret values out of guards and public calculations. `UnseenSource<T>` requires a named `natural` refinement admitting the complete `0..=65535` domain with no excluded values, and `UnseenSource.read(input)` preserves that domain in the resulting `Unseen<T>`.

```mairon
type SecretWord = natural where itself <= 65535
function acquire(input: UnseenSource<SecretWord>) -> Unseen<SecretWord> { return UnseenSource.read(input) }
function matches(key: Unseen<SecretWord>, candidate: SecretWord) -> Unseen<bool> { return key == candidate }
function preserve(key: Unseen<SecretWord>) -> Unseen<SecretWord> { return key }
function wrap(value: SecretWord) -> Unseen<SecretWord> { return preserve(Unseen(value)) }
```

For a hosted native entry, consume the input once. After acquisition you may move the live protected binding or compare it with a public literal of the same kind. Comparisons may nest if each compares the protected operand with one literal. End with a public integer literal. The protected result is discarded. Direct launch exits with an error. A trusted host supplies the designated input and authorized executable identity.

```mairon
type SecretWord = natural where itself <= 65535
function main(input: UnseenSource<SecretWord>) -> natural {
    bind credential to UnseenSource.read(input)
    bind differs to (credential == 7) == false
    return 0
}
```

Use `import helper` to load a sibling `helper.mai`. Declare callable exports with `export function` and call them as `helper.run()`. Run `forge check` on the entry file to check the full import graph. The caller needs every capability declared in the imported function's signature.

Pass a host-issued authority for one file as `permit: show FileRead`. Application code can borrow and delegate this authority. Forge has no issuer or runtime file operations yet. Use the built-in `FileHandle` for opened files. Handle both outcomes of `Disk.open`. Close or transfer the handle on each success path. The failure arm receives no handle. Both operations require `! {Disk}` and are checked statically.

```mairon
function inspect(file: show FileHandle) -> natural { return 1 }
function probe(permit: show FileRead) -> natural ! {Disk} {
    if bind file to Disk.open(permit) {
        bind status to inspect(show file)
        Disk.close(file)
        return status
    } else {
        return 0
    }
}
```

An immutable local can hold an arithmetic expression or a call result. Use a public `bool` expression as the guard. Use `true` and `false` as Boolean literals. Compare numbers of the same family directly, and use `==` or `!=` for Booleans. Forge carries the condition into the true arm and its inverse into the false arm, including through immutable aliases.

```mairon
type Amount = natural where itself <= 65535
function divide_or_zero(amount: Amount, divisor: Amount) -> natural {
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
function inspect(s: show Socket) -> natural { return 1 }
function forward(s: Socket) -> Socket {
    bind status to inspect(show s)
    return s
}
```

Use arithmetic, unary negation on `integer`, parentheses, and nested calls in bindings, returns, and call arguments. Intermediate results widen automatically up to 64-bit signed/unsigned representations, so `(a + b) / 2` does not overflow even when `a + b` exceeds the operand bounds. Forge checks every input allowed by their types for zero divisors, negative `natural` results, representation bounds, and the declared result refinement:

```mairon
type Amount = natural where itself <= 65535
type Temperature = integer where itself >= -100 && itself <= 200
function average(a: Amount, b: Amount) -> Amount { return (a + b) / 2 }
function offset(t: Temperature) -> integer { return t - 50 }
```

Refinement checking requires the Z3 installation pinned by the Forge distributor at compiler build time. If Z3 is unavailable or cannot decide a query, report the failed verification and fix the solver setup before claiming proof. Lexing and parsing work independently.

Save source in a `.mai` file. Run `forge check path/to/file.mai` after editing it. From a Forge source checkout, use `cargo run --offline -- check path/to/file.mai`. For syntax problems, `forge lex` prints tokens and `forge parse` prints the syntax tree. Both take the same file argument. A successful `check` verifies the entry file and its reachable modules.

```mairon
type Port = natural where itself >= 1 && itself <= 65535
type RegisteredPort = natural where itself >= 1024 && itself <= 49151

function https_port() -> Port { return 443 }
function as_port(port: RegisteredPort) -> Port { return port }
```

Keep functions pure by omitting the effect list whenever they can do their work within that contract.

```mairon
function configured_port() -> natural ! {Env} { return 443 }
function service_port() -> natural ! {Env} { return configured_port() }
```

Read [the grammar](references/grammar.md) for supported argument forms and capability names. Use checked code by default. Forge rejects `shadow` and `Shadow` unless the operator supplies a project approval file matching a snapshot authorized by the toolchain distributor. A declared refinement must admit at least one value of its underlying mathematical family, and every whole-number parameter requires finite bounds.

Forge checks the resolved call graph across modules (acyclic calls, maximum static depth 64, maximum 1,000,000 static invocations). `forge --json check file.mai` emits a `forge.check.v1` record on stdout on success and JSON diagnostics on stderr on failure. Council checks that the resolved program matches admitted source and replays resource moves, loans, effects, authority, return provenance, and numeric obligations. Native publication requires separate Council verification.
