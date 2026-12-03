# Mairon Language Specification (v0.1 Draft)

## 1. Scope and trust boundary

This specification describes the current Forge prototype. It checks public `u16` arithmetic and refinements, linear resource use and borrowing, effect declarations, and source-level secret handling. Native execution supports pure public integer programs. Long-term language objectives are defined in the [language vision](VISION.md).

Forge rejects unsupported constructs and fails verification when a required obligation cannot be established. Verification outcomes describe the evidence Forge established under its documented assumptions. Native builds also retain defensive checked arithmetic.

The bootstrap trusts Forge's implementation, the authenticated Z3 and native toolchains and their libraries, the protected build environment, the host operating system, and hardware. Verification checks the contracts expressed in source. Whether a contract captures the application's intended policy remains the responsibility of its author. See [Compilation Pipeline](#8-compilation-pipeline) for the enforcement and trust boundaries.

---

## 2. Lexical Structure & File Extensions

* **Source File Extension:** `.mai`
* **Build & Toolchain CLI:** `forge` (`forge lex`, `forge parse`, `forge check`, `forge build`, `forge toolchain-id`)
* **Comments:** Single-line `//` and block `/* ... */`
* **Identifiers:** Names begin with an ASCII letter or underscore and may continue with ASCII letters, underscores, and digits. Single quotes allow an identifier to use a reserved spelling, as in `'shadow'`. The receiver and refinement subjects `myself` and `itself` are reserved in both forms.

### 2.1 Reserved Keywords
```text
function  export    import    type      linear    resource
bundle    either    ability   grant     bind      start
show      lend      myself    itself    where     if
else      match     return    for       in        while
true      false     shadow
```

`to` and `at` are ordinary identifiers that serve as separators in the corresponding binding syntax.

---

## 3. Type System & Automated Proofs

### 3.1 Primitive Types

`u16` is the supported primitive type, with values from 0 through 65535. Forge uses mathematical integers internally to check arithmetic before native execution. Wrapping and saturating arithmetic, additional numeric types, booleans, unit, and text values are currently unsupported.

### 3.2 Refinement Types

Use `bind name to expression` for an immutable local and `start name at expression` for a mutable local. The prototype supports lending mutable resource bindings. Assignment remains planned. A terminal `if` compares an integer name with a decimal literal and requires an `else` arm. Each arm ends in a return or another complete conditional. Aliases of the tested value carry the condition in the true arm and its inverse in the false arm. Locals declared inside an arm are scoped to that arm.

Expressions in bindings, returns, and call arguments allow nested calls, parentheses, and binary arithmetic. Multiplication, division, and remainder bind more tightly than addition and subtraction. Operators of equal precedence associate to the left. Forge checks every intermediate before using it and retains its exact arithmetic relationship to earlier values. Calls supply a fresh value constrained by their declared result type. Both operands must fit `u16`. Forge models the result as a mathematical integer and proves it fits both `u16` and the declared result refinement. Division rounds down and remainder uses the same quotient. Both require a nonzero divisor. Two occurrences of the same parameter denote the same input value.
Use `where` with one or more comparisons of `itself` against unsigned decimal literals, joined by `&&`. Supported comparisons are `==`, `!=`, `<`, `<=`, `>`, and `>=`. Forge translates symbolic obligations for these refinements to SMT-LIB integer formulas and checks them with a local Z3 executable.

Forge rejects a declared refinement if no `u16` value satisfies all its comparisons.

Every expression literal must fit `u16`, including in unreachable branches. Forge checks a literal directly against the expected refinement when the proof context has no path assumptions. A parameter assumption includes the primitive range. Execution-dependent arithmetic obligations use path conditions.

```mairon
type NonZero = u16 where itself != 0
type Port = u16 where itself >= 1 && itself <= 65535
```

* Native lowering erases verified refinement predicates and retains defensive checked arithmetic.
* Forge accepts an obligation only if the assumptions together with the negated requirement are unsatisfiable. A satisfiable obligation produces a counterexample. An unknown result, timeout, or solver failure prevents successful verification.

---

## 4. Memory & Resource Ownership

### 4.1 Supported ownership rules

Forge distinguishes copyable public integers, movable secret integers, owned linear resources, and resource borrows. The current borrow checks apply to source-level resource use. General memory management and concurrency are unavailable.

### 4.2 Linear Resources (Exactly-Once Use)
Types declared with `linear resource` must be explicitly consumed before leaving scope. Each return path must transfer every owned handle exactly once. Binding a handle to an immutable local moves ownership into that name. Returning the handle or passing it to a matching function parameter transfers ownership out. Each resource declaration creates a distinct type. A parameter of type `show T` borrows a resource of the same declared type. An explicit borrow in a call argument lasts through the call, including evaluation of later arguments. Multiple shared borrows may coexist. A parameter of type `lend T` requires exclusive access. A mutable local declared with `start` or an exclusive `lend` parameter may be lent with `lend name`. The same binding may also be lent with `show name` for shared access. A shared reference cannot grant exclusive access. Assigning or passing an exclusive reference by value moves that reference. An explicit reborrow ends with its call. Forge rejects moves during the loan, borrowing after a move, and returning a borrowed reference. The prototype provides a built-in linear type, `FileHandle`. Both file operations require `! {Disk}`. In `if bind file to Disk.open(permit)`, only the success arm owns a handle. The failure arm must also return. `Disk.close(file)` consumes an owned file handle. The checker verifies ownership and capability contracts. Runtime file I/O remains part of the backend work.

```mairon
function probe_config(permit: show FileRead) -> u16 ! {Disk} {
    if bind file to Disk.open(permit) {
        Disk.close(file)
        return 1
    } else {
        return 0
    }
}
```

---

## 5. Algebraic Capabilities (Effect System)

Forge checks capability declarations on local and imported calls. Every capability declared by the callee must appear in the caller's signature. Forge resolves the callee's parameter and result types in its defining module, then checks the call against that signature.

Each `.mai` file is a module. `import helper` loads `helper.mai` from the entry file's directory, and `helper.run()` calls a function declared there with `export function`. An import is visible only in its declaring file. Forge checks every reachable module once, including unused imports and cycles. Imports use local files whose canonical paths stay in the entry directory. Each user-defined resource belongs to its declaration. The built-in `FileHandle` is shared across modules.

Declare effects in a function signature with `! { ... }`. An omitted or empty list declares a pure function. Forge recognizes `Console`, `Disk`, `Network`, `Clock`, `Random`, `Env`, and `Shadow` and checks their propagation through calls. An effect declaration grants no external authority. The checker models `Disk.open` and `Disk.close` as described in Section 4.2, and `Shadow` requires separate authorization as described in Section 7. Console, network, clock, random, and environment operations are unavailable.

---

## 6. Secret Protection (`Unseen<T>`)

The prototype supports `Unseen<u16>` and the equivalent spelling `Secret<u16>`. Use `Unseen(value)` to wrap a checked public integer. A secret may be moved into a local, passed to a secret parameter, returned as a secret, or dropped. Forge rejects implicit wrapping, public conversions, branching on a secret, arithmetic on a secret, and secret borrows. An approved `shadow` return still enforces the secret type boundary. These are source-level checks. Constant-time operations and zeroization require backend support.

---

## 7. Authorized trusted returns (`shadow`)

Forge supports `shadow` as an exceptional, separately authorized trust boundary for return refinements.

* By default, `forge check` and `forge build` reject every `shadow` block in the application and its included dependencies. Comments and strings may contain the word `shadow`.
* Only a toolchain-authorized project snapshot may approve an individual module for `shadow`. Dependencies cannot approve themselves, and Forge provides no blanket override.
* Even in an approved module, every function containing a `shadow` block must explicitly declare the `Shadow` effect. The developer is responsible for any invariants Forge is instructed to trust inside the block.
* Forge reports the source location of a rejected block or an accepted trusted return. Native builds exclude trusted blocks.

The prototype accepts `shadow { return expression }` at the end of a function or branch. It trusts the declared result refinement at that return. The underlying type, arithmetic, capability, and ownership checks still apply. Foreign calls and general unchecked block bodies await backend support.

To check an already authorized snapshot, pass `--shadow-config <file>` after the entry file in `forge check`. The config must be in the entry file's directory. List one exact module filename, such as `driver.mai`, per line. The distributor must verify the exact sources, canonical paths, import graph, effects, and trusted return operations before embedding the review identity in Forge via `FORGE_APPROVED_SHADOW_SHA256` at build time. Forge reads approvals only from the file explicitly supplied on the command line. It prints each trusted block's file, line, and column after a successful check.

```mairon
type NonZero = u16 where itself != 0

function assume_nonzero(value: u16) -> NonZero ! {Shadow} {
    shadow {
        return value
    }
}
```

---

## 8. Compilation Pipeline

Verification applies to the checked source subset described above. Native execution supports the narrower subset described below.

After source admission and before symbolic verification, Forge resolves the whole import graph into immutable syntax with declaration-identity and expression-type tables. The verifier uses these identities for moves, loans, guards, calls and nominal contracts. Only successful verification produces the project consumed by native projection.

1. **Frontend (`forge parse`):** Lexes and parses `.mai` source files into a syntax tree.
2. **Verification Engine (`forge check`):**
   * Runs borrow and linear resource analysis.
   * Verifies capability propagation (`! { ... }`).
   * Generates verification conditions and dispatches them to Z3.
3. **Backend (`forge build`):** After checking the import graph, Forge projects supported functions into a typed native representation. Its values are public `u16` integers. Calls and local reads carry the declaration identities selected during checking. The Rust backend consumes this representation and compiles the result using the pinned `rustc` and the local linker. It erases refinements and retains checked arithmetic. The executable calls the entry module's `function main() -> u16` and prints the result as a decimal line. Native resource handling, trusted blocks, and secret values remain planned.

Forge checks the resolved call graph across modules. The current finite computation subset admits acyclic calls with a maximum static depth of 64 functions. Persistent execution and recursive termination proofs remain planned.

On Windows, a dedicated Forge worker joins a non-breakaway Job Object before launching Z3. The job admits the worker and one solver process and caps their combined committed memory at 384 MiB. Closing the worker terminates remaining job members. The parent enforces a six-second deadline and an 8 KiB limit on each output stream. On little-endian Linux x86-64 and AArch64, Forge installs a seccomp filter and hard resource limits before executing the solver. The filter permits threads in the solver process and denies new processes. The address space limit is 384 MiB and the CPU limit is six seconds. Hosts without an implemented containment backend fail closed on solver queries. Z3's interpretation of the proof obligation and its unsatisfiability decision remain trusted.
Forge also bounds total function invocations from each possible entry to one million. The static upper bound counts repeated calls and conservatively includes both arms of conditionals. It measures function invocations, not wall-clock time or memory.

### Information flow and observable behavior

Forge currently distinguishes public integers, opaque secret integers, owned resources and borrowed resources. It checks these categories at bindings, arguments and returns. Moving a secret preserves its classification. The supported expression language cannot inspect a secret to choose a branch, select an arithmetic operation or produce a public return value. Trusted refinement returns still enforce the underlying secret boundary. Secret values are outside the native backend's supported subset.

The source-level observer model includes public returns, branch-dependent success and failure, and the sequence and targets of public effects. Source typing alone gives no machine timing, speculative execution, memory remanence or constant-time guarantee.

External input, declassification, logging, compound secret values, and concurrency are currently unavailable.

The prototype checks the `FileRead` contract at source level. Forge provides no runtime issuer, and the native backend rejects file operations.

### Toolchain setup

Solver-backed checking requires Windows or little-endian Linux x86-64 or AArch64 with seccomp support. Before compiling Forge, set `FORGE_TRUSTED_Z3` to the absolute path of an authenticated Z3 executable and `FORGE_TRUSTED_Z3_SHA256` to its independently verified SHA-256 digest. The toolchain distributor must protect the executable, parent directories, and libraries from project writes.

For native builds, pin the actual Rust compiler executable using `FORGE_TRUSTED_RUSTC` and `FORGE_TRUSTED_RUSTC_SHA256`. Set `FORGE_NATIVE_SYSROOT` and `FORGE_NATIVE_LINKER` to absolute paths and set `FORGE_NATIVE_LIB_DIRS` to the ordered platform path list of SDK library directories. On Windows MSVC this typically includes the MSVC, Windows SDK UM, and UCRT library directories for the target architecture.

Measure the independently authenticated installation with `forge toolchain-id <sysroot> <linker> [library-directory ...]`. Embed the result as `FORGE_NATIVE_TOOLCHAIN_SHA256` when compiling the distributed Forge binary. An initial Forge build can run the measurement before pins are provisioned. The installation must stay protected throughout compilation. Linux artifact publication requires hard-link support.

With the pins configured, run `cargo run --offline -- build examples/hello.mai -o hello.exe` on Windows. Use `hello` as the output filename on Linux. The resulting executable prints `42`.

### Native build records

A successful `forge --json build` emits one unsigned `forge.native-build.v1` record. Module index zero is the entry. Each module records its canonical path, SHA-256 digest of the parsed bytes, and import aliases mapped to module indices. The record includes the executable digest before publication, generated Rust digest, Forge and rustc executable digests, and the configured solver pin. A solver pin identifies the configured tool even for a build without a solver query. Independent reproduction still depends on the linker, sysroot, compiler libraries, operating system, and protected build environment.

Native builds measure the pinned sysroot's bin and lib trees, the executable linker's directory (including its helpers), and the ordered SDK library directories. The build record carries the resulting native_toolchain_sha256. Forge supplies explicit sysroot and linker arguments, clears inherited environment variables and uses the staging directory for subprocess working and temporary files. Toolchain and staging directories must remain protected for the entire build. Host OS libraries, registry configuration, and any implicit target-specific driver inputs outside the measured trees remain trusted.

### Review boundaries and compilation limits

Source admission compares the resolved pathname of the opened handle with the expected canonical path. Authorization covers the captured bytes and import graph. Replacing a file with identical bytes at that path preserves content authorization.

Forge limits a checked project to 1 MiB of source, 128 modules, and 65,536 tokens. Solver requests share a 60-second verification deadline, 512 requests and 8 MiB of serialized input, with a 256 KiB per-request ceiling. Compilation runs in a 2 GiB Windows job or with a 4 GiB Linux process address-space ceiling. The current native compiler deadline is 60 seconds. These are compiler execution limits. Exhaustion rejects the operation. Native staging uses an owner-only Unix directory or a protected owner-and-system Windows ACL. On Linux and Windows publication uses the open measured file. A process with the build user's own privileges, or authority to replace trusted ancestors, remains inside the build trust boundary.

Forge authenticates Z3 for each launch. Linux launches through the measured descriptor and requests termination on parent death. Windows holds the executable open against writes and deletion. The loader, dynamic libraries, kernel, and tool installation remain trusted. Resource containment leaves host-user filesystem authority; on Windows the Job Object also leaves host-user network authority. Linux restricts new sockets and selected cross-process syscalls. A hostile solver running under the same identity requires additional OS isolation.

Successful `forge --json check` commands emit a `forge.check.v1` record on stdout. The outcome is `verified` or `verified-with-trusted-assumptions`. The latter includes each site that trusts a return refinement. Failed checks emit diagnostics on stderr with the `rejected` outcome.
