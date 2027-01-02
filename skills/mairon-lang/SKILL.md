---
name: mairon-lang
description: Write, review, and check Mairon .mai programs with Forge. Use when authoring refinement types and functions or diagnosing a rejected Mairon program.
---

# Write checked Mairon

Carry a mutable public bundle through a loop with `start` and replace it with `set` when fields change together. The right-hand side reads the preceding version. Local numerical fields and array elements can widen across replacements without explicit machine widths. Exclude other alternatives before installing a returned payload, as in the [PDF calculator](../../examples/pdf-calculator/main.mai).

Keep the entire import graph pure and public when any module uses an array. Use fixed-length arrays with `forge check`, `forge build`, and `forge verify` in pure modules. Nest arrays and public copyable composites. Use finite named refinements for numerical leaves of immutable parameters. Match every dimension and nominal type at calls and returns. Annotate empty lists. Prove both bounds and intermediate arithmetic at every bracket. Guard Either payloads by selecting their alternative or excluding all others. Use `bind` for snapshots and `start` for independently mutable values. A write checks indices before evaluating the replacement against the old value. Preserve enclosing predicates. Use related fields from the same element and version: a sum guaranteed for one bundle need not hold across two. Ordinary non-generic array functions over scalars and refinements can be exported and imported across modules; module-local composites and generics remain local. Native builds enforce a 4088-byte per-function stack frame limit and 4096-byte code limit without unrolling loops.

Validate a range once before building its bundle. Reject `offset > capacity` before subtracting, then reject `length > capacity - offset`. The continuing path proves `offset + length <= capacity` for those values. See the [TrueType example](../../examples/truetype/main.mai).

```mairon
type Score = natural where itself <= 100
bundle Row<T> { cells: Array<T, 2> }
function main() -> Score {
    start rows at [Row<Score>{cells:[1,2]}]
    bind old to rows
    set rows[0].cells[1] to 9
    return old[0].cells[1]
}
```

Use a strict bound and a constant counter step on every continuing path. Forge infers per-visit accumulator bounds. A single unconditional write at each successive position can establish an exact fill. See the [grammar](references/grammar.md) for limits. `F1105` with `details.abstraction` of `call-contract` or `loop-invariant` means insufficient proof, not a demonstrated failing execution.

```mairon
type Pixel = natural where itself <= 255
function average(values: Array<Pixel, 9>) -> Pixel {
    start index at 0
    start total at 0
    while index < values.length {
        set total to total + values[index]
        set index to index + 1
    }
    return total / values.length
}
```

```mairon
type Percentage = natural where itself <= 100
function score(scores: Array<Percentage, 3>, i: Percentage) -> Percentage {
    if i >= scores.length { return 0 }
    return scores[i]
}
function main() -> Percentage {
    start scores: Array<Percentage, 3> at [10, 20, 15 + 15]
    bind previous to scores
    set scores[2] to previous[0] + 30
    return score(scores, 2)
}
```

Let Forge infer numerical families across nested arithmetic and generic calls. A typed operand on either side can supply the family for a literal expression. Bounds from different calls stay separate when checking their results.

Use ordinary calls for local pure generic functions. Forge infers type arguments and collects operation requirements even in unused templates. Use `forge parse` to inspect `requirements_v1`. Follow calls in a requirement diagnostic to the operation imposing the constraint. Each concrete instance must still satisfy its numerical and structural contracts. Use the same named type for established arguments sharing a parameter. A scalar literal can adapt to that type, but `[1]` infers `natural`. Bind the array with its intended element type before passing it. Write concrete arguments on bundle constructors and Either alternatives, as in `Box<bool> { value: true }` and `Choice<bool>.Empty`. Check the active alternative before accessing a payload. Use a qualified alternative on the right of the guard. Repeat the check after a loop for mutable values. Keep generic modules free of imported calls, protected operations and effects. Outside array projects, omit imports and exports. In array projects an ordinary export can call a local generic.

Keep the call graph acyclic, including ordinary functions called from templates. Repeated uses of the same declaration and ordered types share one specialization. Generic function, bundle and Either applications share a project limit of 1,024 instances. Ordinary declarations consume no specialization slots.

For source checking, transfer a linear resource once or borrow it with `show` or `lend`. Reusing an input in two fields requires a copyable value. Keep resource declarations out of generic composite modules and native builds.

```mairon
linear resource Socket
function inspect<T>(value: show T) -> natural { return 1 }
function relay<T>(value: T) -> T {
    bind status to inspect(show value)
    return value
}
function forward(socket: Socket) -> Socket { return relay(socket) }
```

Write an explicit `return` on every path that reaches the end of a function, including unused generic functions returning `unit`. Use a bare `return` for `unit`.

Check divisors and literal results in unused templates too. A caller's expected result can select a refinement that the callee's literal must satisfy. An immutable binding annotated with `T` can still have a known numerical value.

Public numerical parameters can obtain finite bounds from all verified calls, including ordinary calls across modules. Declare a refinement when the application requires it. Forge checks its full domain. An unrefined parameter without a complete finite calling domain fails verification.

```mairon
function identity<T>(value: T) -> T { return value }
function double(value: natural) -> natural { return value * 2 }
function main() -> natural { return identity(double(21)) }
```

Mairon's ordinary whole-number types are `natural` (nonnegative mathematical integers) and `integer` (signed mathematical integers, including negative values). Neither has a fixed machine width; public fixed-width types such as `u16` or `i64` do not exist. Express meaningful mathematical bounds in `where` clauses (joined with `&&`). Every executable whole-number parameter requires finite mathematical bounds, while return bounds and intermediate widths are inferred automatically. Shaper infers compact 8/16/32/64-bit signed or unsigned native representations and widens intermediates automatically when needed. Mixed arithmetic between `natural` and `integer` is rejected; nonnegative literals adapt to their expected family while negative literals belong to `integer`. Division (`/`) and remainder (`%`) use Euclidean semantics (`a = b * q + r`, `0 <= r < abs(b)`).

Use `forge build main.mai` to build a new sibling executable and `forge verify <executable>` to check its embedded Inscription offline. On Windows x64 and Linux x86-64, pure public programs can use locals, calls, comparisons, negation, arithmetic, and conditional continuations. A public entry `main()` takes no arguments. A bounded `natural` or `integer` result prints as a decimal line. A returning `unit` entry completes without output. A `closed-public-machine-verified` receipt covers the entry return contract and universal symbolic validation of each compiled x86-64 function. When `entry_behavior` is `unclaimed`, execution may return or continue indefinitely. Read `return_contract` for the type of any returned value. Only use `result` as a prediction when present. Standalone replay checks recorded parameter and return refinements, inferred representations, and Euclidean arithmetic. Direct guards such as `if n != 0` can establish a safe divisor. Use `forge verify <executable> --source main.mai` to check supported public source projects against artifact evidence.

Use single quotes to escape a keyword as a name, such as `'shadow'` or `'set'`. `myself` and `itself` are reserved even when quoted. `to` and `at` also work as ordinary names.

Use `bind name to expression` to capture a value in an immutable local. Use `start name at expression` for an initialized mutable local, and `set name to expression` to replace its current value. The right-hand side can use the current value of the target. An optional `: type` after the binding name describes a public scalar contract. Forge checks every assignment against the binding's original type, including every predicate of a named refinement. It infers fresh finite bounds as values change and selects the machine widths.

```mairon
type Percentage = natural where itself <= 100
function main() -> natural {
    start progress: Percentage at 80
    bind previous: natural to progress
    if progress < 90 {
        set progress to progress + 10
    }
    return progress - previous
}
```

Use `set` with available mutable public whole numbers or Booleans. Each branch has its own state and lexical scope. Forge checks the state from each continuing arm before subsequent statements. A guard about an old value can still justify an operation on an immutable snapshot, while a later assignment has its own proof obligations.

Use a `bundle` for fields that belong together and an `either` for exclusive alternatives. Name every field once in a constructor. For `bundle Done {}` use `Done {}`. A call executes once even when the result needs no data bytes. Use public copyable fields and ensure numerical arguments have provable finite bounds. A result can combine full-width natural and integer fields, Boolean, unit and nested values. Functions can return through conditionals, early exits and loops. Keep composite types local to their module. Export scalar interfaces or, in array projects, arrays over public scalars and refinements. A comparison with a qualified alternative checks its identity. Access a payload only after establishing its alternative.

```mairon
type Count = natural where itself <= 100
bundle Stock { free: Count used: Count }
    where itself.free + itself.used == 100
either Report { Empty Current { stock: Stock } }

function used(r: Report) -> natural {
    if r == Report.Empty { return 0 }
    return r.stock.used
}

function main() -> natural {
    start s at Stock { free: 100 used: 0 }
    set s to Stock { used: s.used + 10 free: s.free - 10 }
    return used(Report.Current { stock: s })
}
```

Use `set p.x to value` when the individual change preserves every enclosing contract. Use a whole replacement when several fields must change together. An immutable copy keeps the earlier value. See the [grammar](references/grammar.md) for composite calling and proof limits.

Use a public Boolean as the `while` guard. For a counted loop, use a strict comparison with a stable finite bound and consistent net progress on each repeating path. You can compose assignments, keep snapshots and update other values by different amounts on different paths. Forge infers how the counters change together. For a partial array traversal, reject `count > data.length` before `while i < count`. Keep the validated value stable. A read after `set data[i] to value` can use the stored bounds when the array version and index still match. You do not write an invariant.

```mairon
type Amount = natural where itself <= 1000

function process(total: Amount) -> natural {
    start remaining at total
    start processed at 0
    while remaining > 0 {
        set remaining to remaining - 1
        set processed to processed + 1
    }
    return processed
}
```

Use `continue` to retest the nearest guard, `break` to leave the loop and `return` to leave the function. Some nested loops can update outer state. Pure loop-free helpers can contribute to updates. Loops can also carry several Booleans or bounded numbers without a counter. Forge can infer that two values keep the same sum across opposite updates and simultaneous resets. A final `while true` can run indefinitely. A non-returning entry has no output result. See the [grammar](references/grammar.md) for limits.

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
type Number = integer where itself >= -100 && itself <= 100
function divide_or_zero(amount: Number, divisor: Number) -> Number {
    bind d to divisor
    if d == 0 {
        return 0
    }
    return amount / divisor
}
```

Omit `else` when the false path should proceed directly to the next statement. Continuing arms can share a later `return`. Every reachable end of a function requires an explicit return. Binding a resource moves it immediately. Continuing arms must agree on the availability of resources that remain in scope. Each return path must transfer any remaining owner.

Declare `-> unit` for a function whose result carries no information. Use bare `return` or return an ordinary call that produces unit. You can bind the result of a unit call using `bind`.

```mairon
function perform(enabled: bool) -> unit {
    if enabled { return }
    return
}

function main() -> unit {
    bind completed to perform(false)
    return
}
```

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

For a signed divisor, handle zero once before `/` or `%`. Either sign is then allowed. Guard the value you actually use; assigning a replacement does not transfer the proof.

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

Forge checks the resolved call graph across modules (acyclic calls, maximum static depth 64, maximum static call expansion of 1,000,000 sites including the entry, with no bound on repeated runtime calls). `forge --json check file.mai` emits a `forge.check.v1` record (a source-only `forge.array-check.v1` receipt for arrays) on stdout on success and JSON diagnostics on stderr on failure. Council checks that the resolved program matches admitted source and replays resource moves, loans, effects, authority, return provenance, and numeric obligations. Native publication requires separate Council verification.
