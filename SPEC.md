# Mairon Language Specification (v0.1 Draft)

## 1. Scope and trust boundary

This specification describes the current Forge prototype. It checks public `u16` arithmetic and refinements, linear resource use and borrowing, effect declarations, and source-level secret handling. Forge establishes the result of supported closed public scalar programs during compilation. On x86-64, a left-associated chain of up to 101 additions of public word literals uses a native MOV followed by one ADD per operation and RET. Each ADD consumes the preceding accumulator value. Other supported closed public entries can execute arithmetic, comparisons, inlined calls and conditional branches in a checked native leaf. Entries exceeding the storage or encoding bounds use the independently checked precomputed-result rule. For entry expressions built from public word literals and arithmetic, Shaper lowers each operation to a straight-line block with explicit operand and result identities before computing its checked value. Standalone replay of the public-native-add rule binds every immediate operand and the entire instruction sequence to the arithmetic evidence. Council independently checks the expression derivation and the emitted return value. Standalone Council replay checks the artifact under its recorded rule. Original source identity and all original refinement contracts remain outside that standalone claim. The hosted credential entry reads and erases one protected input. Supported comparisons on that input are eliminated before execution. Long-term language objectives are defined in the [language vision](VISION.md).

Forge rejects unsupported constructs and fails verification when a required obligation cannot be established. Verification outcomes describe the evidence Forge established under its documented assumptions. Native builds also retain defensive checked arithmetic.

The bootstrap trusts Forge's implementation, the authenticated Z3 and native toolchains and their libraries, the protected build environment, the host operating system, and hardware. Verification checks the contracts expressed in source. Whether a contract captures the application's intended policy remains the responsibility of its author. See [Compilation Pipeline](#8-compilation-pipeline) for the enforcement and trust boundaries.

---

## 2. Lexical Structure & File Extensions

* **Source File Extension:** `.mai`
* **Build & Toolchain CLI:** `forge` (`forge lex`, `forge parse`, `forge check`, `forge verify-calls`, `forge verify-intervals`, `forge build`, `forge toolchain-id`)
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

`u16` is the unsigned integer type, with values from 0 through 65535. Forge uses mathematical integers internally to check arithmetic before native execution. Wrapping and saturating arithmetic, additional numeric types, unit, and text values are currently unsupported.

### 3.2 Refinement Types

Use `bind name to expression` for an immutable local and `start name at expression` for a mutable local. The prototype supports lending mutable resource bindings. Assignment remains planned. A terminal `if` requires a public `bool` and an `else` arm. The two Boolean literals are `true` and `false`. Integer comparisons produce a Boolean. Booleans support equality and inequality. Comparisons bind less tightly than arithmetic. Integers and Booleans never implicitly convert. The [Boolean model](proofs/Booleans.v) defines the typed comparison rules and proves that a public observer cannot distinguish protected results, and that ordinary guards admit only public Booleans. It models logical results only. Each arm ends in a return or another complete conditional. Aliases of the tested value carry the condition in the true arm and its inverse in the false arm. Locals declared inside an arm are scoped to that arm.

Expressions in bindings, returns, and call arguments allow nested calls, parentheses, and binary arithmetic. Multiplication, division, and remainder bind more tightly than addition and subtraction. Operators of equal precedence associate to the left. Forge checks every intermediate before using it and retains its exact arithmetic relationship to earlier values. Calls supply a fresh value constrained by their declared result type. Both operands must fit `u16`. Forge models the result as a mathematical integer and proves it fits both `u16` and the declared result refinement. Division rounds down and remainder uses the same quotient. Both require a nonzero divisor. Two occurrences of the same parameter denote the same input value.
Use `where` with one or more comparisons of `itself` against unsigned decimal literals, joined by `&&`. Supported comparisons are `==`, `!=`, `<`, `<=`, `>`, and `>=`. Forge translates symbolic obligations for these refinements to SMT-LIB integer formulas and checks them with a local Z3 executable.

Forge rejects a declared refinement if no `u16` value satisfies all its comparisons.

Every integer expression literal must fit `u16`, including in unreachable branches. Forge checks a literal directly against the expected refinement when the proof context has no path assumptions. A parameter assumption includes the primitive range. Execution-dependent arithmetic obligations use path conditions.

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

Use `Unseen<u16>` for a credential or other secret whose representation requires concealment. Use `Unseen(value)` to wrap a public integer or Boolean. Comparing compatible operands produces `Unseen<bool>` if either operand is protected. Comparing protected values consumes them under the same affine rules as a call. A protected Boolean cannot control a branch or satisfy a public result type. A secret may be moved into a local, passed to a secret parameter, returned as a secret, or dropped. Forge rejects implicit wrapping, public conversions, branching on a secret, arithmetic on a secret, and secret borrows. An approved `shadow` return still enforces the secret type boundary. These are source-level checks. The host can designate one protected input with the opaque linear type `UnseenSource<u16>`. The only acquisition operation, `UnseenSource.read(input)`, consumes the owned source and yields `Unseen<u16>`. Application code cannot construct or borrow a source. Each path must consume or transfer ownership. Acquisition confers no disclosure authority. A hosted native entry reads once, may move the protected slot or compare it with a compatible public literal, and returns a public integer literal. Comparisons can nest within one binding. Each comparison consumes the inner protected value and takes one compatible public literal on either side. Each counts separately toward the 1024-step limit. The final protected value is discarded. Forge erases total comparisons on this path. Native operations requiring a materialized protected comparison result remain unsupported.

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
3. **Backend (`forge build`)** — On Windows x64 and Linux x86-64, Shaper constructs a PE or ELF image from the admitted public program or hosted credential entry. Council replays the measured executable before publication. A pure public entry prints its result as a decimal line. A hosted entry consumes a designated input and returns a public word to its host. The Rust translation remains available for bootstrap targets and differential tests. Native file operations and trusted blocks remain unsupported.

Forge checks the resolved call graph across modules. The current finite computation subset admits acyclic calls with a maximum static depth of 64 functions. Persistent execution and recursive termination proofs remain planned.

On Windows, a dedicated Forge worker joins a non-breakaway Job Object before launching Z3. The job admits the worker and one solver process and caps their combined committed memory at 384 MiB. Closing the worker terminates remaining job members. The parent enforces a six-second deadline and an 8 KiB limit on each output stream. On little-endian Linux x86-64 and AArch64, Forge installs a seccomp filter and hard resource limits before executing the solver. The filter permits threads in the solver process and denies new processes. The address space limit is 384 MiB and the CPU limit is six seconds. Hosts without an implemented containment backend fail closed on solver queries. Z3's interpretation of the proof obligation and its unsatisfiability decision remain trusted.
Forge also bounds total function invocations from each possible entry to one million. The static upper bound counts repeated calls and conservatively includes both arms of conditionals. It measures function invocations, not wall-clock time or memory.

Before accepting the resolved graph, Forge traverses the admitted syntax again, resolves calls against module declarations and imports, and checks agreement with the call targets used by verification and native projection. Every function has a frame rank from 1 through 64 and an invocation bound from 1 through one million. Each call site must lead to a strictly higher rank. A caller's bound must cover itself plus the callee bound at every outgoing call site. Both traversals trust the parser and source admission.

Successful JSON checks include an unsigned module list with SHA-256 digests of the captured source bytes, module start offsets, and import targets indexed into that list. In `call_evidence.bounds`, each function name's global byte offset maps to its frame rank and invocation bound, in that order. Each `sites` triple gives the global byte offsets of the call name, caller declaration name, and callee declaration name. Subtract the containing module's start to obtain the offset within its captured bytes. This evidence covers source-level calls only.

### Information flow and observable behavior

Forge currently distinguishes public integers and Booleans, their protected counterparts, owned resources and borrowed resources. It checks these categories at bindings, arguments and returns. Moving a secret preserves its classification. The supported expression language cannot inspect a secret to choose a branch, select an arithmetic operation or produce a public return value. Trusted refinement returns still enforce the underlying secret boundary. The hosted backend admits protected lifetimes it can reduce to acquiring and clearing one slot.

The source-level observer model includes public returns, branch-dependent success and failure, and the sequence and targets of public effects. Source typing alone gives no machine timing, speculative execution, memory remanence or constant-time guarantee.

The designated credential pipe is the sole native external input. Declassification, logging, compound secret values and concurrency remain unsupported.

The prototype checks the `FileRead` contract at source level. Forge provides no runtime issuer, and the native backend rejects file operations.

An effect declaration cannot issue a permit. A shared loan delegates access to the same resource for the duration of a call and cannot become an exclusive loan. Native file support requires a trusted host to issue a permit bound to an already authorized file object and its permitted operation. Opening must preserve that object identity across concurrent path changes. Extending this model to directory writes, network endpoints or environment variables requires a separately scoped issuer and operation for each.

The checker infers conservative return provenance for each function, including imported calls. A successful JSON check exposes `return_flows` keyed by function declaration offset. The `secret` flag describes the declared return type. Separate flags describe possible dependence on arguments, external state (a modeled file open or protected acquisition), and a trusted return refinement. Locals, arithmetic, wrapping and branch decisions preserve origins. If a callee may depend on arguments, the caller conservatively joins the origins of all supplied arguments. Validation establishes the particular refinement and preserves provenance. These summaries concern return values. An unused call can still perform declared effects or rely on a separately reported trusted operation. A public return or absence of an external origin supplies no authorization or endorsement.

Native execution admits finite public scalar computations with a public integer entry result. Persistent contexts remain unsupported. Their runtime prerequisite is a host-owned budget for work, live memory, stack, and external handles. Calls must share the enclosing budget. Delegating a smaller allowance must reserve it against the parent's balance. Only the host may replenish it. Allocation or acquisition must reserve capacity before it takes effect, and release must return the reservation exactly once, including on failure or cancellation. A server could then process bounded units of work while its host continues to authorize service. Native file I/O requires the same cleanup guarantee for owned handles.

The [opaque-slot model](proofs/Unseen.v) describes moves and drops for a fixed sequence of operations. It treats slot identities, occupancy, success, failure and termination as public observations. With equal initial occupancy, changing the payloads preserves the modeled trace. The model admits no release and abstracts away physical storage. It establishes no register clearing, instruction latency, or cache guarantee. To check it, run `coqc Unseen.v` and `coqchk Unseen` from the proofs directory.

The [credential authority model](proofs/Credential.v) describes a host-issued grant scoped to one protected input. Its successful read can supply only the payload at the identity selected by the host. Its public availability observation is independent of payload contents. The read consumes the grant permanently, including on failure. An authorized host supplies a private input pipe and pins the digest of the entire executable from its own protected authorization record. The grant belongs to the issuing process and is consumed on success or failure. Forge and standalone verification never acquire credentials. Check the authority model with `coqc Credential.v` and `coqchk Credential`.

**Hosted execution.** Direct launch exits with status 1 before acquiring input. For an authorized invocation, `mairon-host` replays Council’s rule, checks the host ABI, copies the position-independent leaf from the measured artifact into a fresh private mapping, seals it read/execute and checks the mapped bytes. The kernel delivers two bytes from the owned pipe directly to a private locked data page. Short or failed delivery releases no result. Linux requires mlock, MADV_DONTDUMP and MADV_WIPEONFORK. Windows requires VirtualLock and Windows Error Reporting exclusion. The runtime validates its linked error-path wipe before acquisition. On completion or a short or failed read, the host erases the entire page before asking the OS to release it. The issuer receives a public result only after disposal succeeds. A disposal error reports failure without reading back the page or retrying release at a possibly recycled address. On Windows, failed removal of the dump exclusion leaves the erased mapping reserved. Rust unwinding also attempts cleanup. Abrupt termination that prevents cleanup from running remains a threat-model limit.

The trusted issuer can launch the dedicated one-shot `mairon-host` executable on Windows x64 or Linux x86-64. The launch record consists of two public hexadecimal arguments, the independently approved SHA-256 digest and the artifact bytes. The issuer provides a separate credential pipe as standard input and receives exactly two little-endian public result bytes on successful completion. The issuer must launch its authenticated worker installation with a trusted loader environment. A regular input file, an invalid image, or a failed acquisition produces failure. Authorization and Council replay precede reading the pipe. Before acquisition the Linux worker sets its process dumpable attribute to zero and reads it back. The Windows worker registers the system stack of its initial thread with Windows Error Reporting for exclusion and retains the registration through exit. Failure to establish the required platform setting rejects the invocation. Before reading input, the worker also establishes terminal handling for instruction, arithmetic and memory-access faults. Linux restores the default fatal dispositions for SIGILL, SIGFPE, SIGSEGV and SIGBUS and unblocks them on the worker thread. On Windows the worker registers a first-priority vectored handler for illegal instruction, integer division by zero, integer overflow, access violation, in-page error and datatype misalignment. It leaves guard-page notifications to normal Windows dispatch. It requests immediate process termination without reading the saved registers. These abrupt fault paths can prevent page cleanup. Other handlers, OS context copies and earlier Windows debugger delivery remain outside this guarantee. Worker isolation currently admits the same read-and-discard contract as the embedded runtime. The embedded grant authorizes only the machine-checked read-and-discard entry. Process setup evidence belongs to the dedicated worker. Its hexadecimal transport is a temporary interface limited to 16,384 artifact bytes and the operating system command-line limit. Live comparisons require a qualified dedicated worker, including a protected saved-context lifecycle and processor-specific leakage evidence.

The only application storage location carrying a credential is this page. The hosted leaf stores immediate zero bytes at successive public addresses. Its loop count is the public page size. Its only return is a public literal. No hosted instruction loads the payload, spills it, calls another function or branches on a protected Boolean. A protected move remains in the same slot. A total comparison whose protected result is ultimately discarded needs no physical result. Acquisition still runs when later uses are erased.

**Observation boundary.** With identical public mapping, size, availability and host conditions, architectural instruction and address traces, public return, iteration count and final page contents are independent of the payload. Physical timing, old-value optimizations in memory hardware, speculative activity outside the checked leaf, privileged snapshots and copies retained by the producer or kernel are outside this result. The host must protect its approval record and pipe, supply a content-independent delivery schedule, and provide the specified mapping and OS protections. The artifact supplies no processor qualification for computations on secret data operands. The [hosted model](proofs/Hosted.v) proves erasure for total protected chains and full-extent overwriting for the accepted byte pattern. For the admitted clearing loop on both ABIs, the model also covers an interruption between any two instructions. Given identical initial public register state, the modeled saved registers and arithmetic flag inputs are independent of page contents at every boundary. If the host restores the exact state and the page has not been modified during interruption, the loop finishes clearing the original extent. The saved pointer still identifies protected memory. Cancellation without resumption and access to that memory require separate host guarantees. Its byte semantics, the Rust recognizer and the running CPU have no mechanized correspondence proof. Run `coqc Hosted.v` followed by `coqchk Hosted`.

The [register cleanup model](proofs/X64Unseen.v) decodes a closed sequence of register copies and full-register clears. Starting with an opaque word in ECX and zero in EDX, successful validation implies both registers are zero at completion. Fetched instruction boundaries and final registers are independent of the input. The model assumes uninterrupted execution and excludes timing, speculation, asynchronous register capture and storage outside those two registers. Run `coqc X64Unseen.v` and `coqchk X64Unseen` in the proofs directory. The [protected comparison model](proofs/X64Comparison.v) decodes a fixed register-only compare, SETcc, zero-extension and cleanup sequence. Its protected result implements the chosen unsigned relation. The model covers all six arithmetic flags. After an accepted full-width destruction of the protected Boolean, RAX, RCX and RDX are zero, and only the parity and zero flags are set among the six. The native regression in `tests/x64_comparison.rs` exercises the six relations and inspects these registers and flags using public fixtures. For each relation, the boundary model identifies two public input pairs whose snapshots differ at every instruction boundary from entry until the protected result is cleared. For all six relations, the native regression samples both operands, the accumulator and the six arithmetic flags at every modeled instruction boundary using public inputs. A copy saved at one of these points needs protection even after the live registers have been cleared. The [host delivery regression](tests/host_context/README.md) interrupts the public fixture after operand cleanup and before result destruction. It checks that a Windows exception filter and a Linux signal handler each receive the Boolean in the saved RAX. A public-fixture continuation transfers the Boolean to a fixed slot and reloads it. Clearing saved RAX before the store loses a true result. Clearing it after the store preserves the later use. The transfer model identifies two instruction boundaries at which both register and slot carry the Boolean, and the probe checks both locations through final destruction. The model assumes exclusive protected storage. The probe uses ordinary storage with public inputs. The [Council transfer rule](src/council/transfer.rs) checks the exact 23-byte fragment and the claimed locations of the Boolean at offsets 0, 3, 8, 11, 18 and 23. The [linked-byte regression](tests/transfer.rs) reads the instructions between labeled observation points in the native fixture. A second regression validates the entire uninterrupted linked fixture, including its calling convention and return, before supplying an exclusive four-byte borrow of a fresh host-protected page in R8. It checks final erasure and adjacent bytes with public Boolean inputs. The host checks slot bounds and uses its normal whole-page disposal path. This structural check runs in the regression suite. It has no production Inscription rule or execution authority. In the model, clearing saved RAX immediately before result destruction removes the remaining input dependence from that frame and preserves the outcome of the checked destruction suffix. At each earlier modeled boundary, operands or arithmetic flags can still distinguish inputs after that same single-register clear. For cooperative abandonment, the model assumes the handler owns a complete list of saved RAX fields and can still write the slot. Restarting cleanup from the beginning clears the slot and the entire list after any modeled prefix if cleanup runs to completion. The native probe checks one delivered frame and one public fixture slot before exiting at each observed boundary. At both boundaries with two live locations, a nested breakpoint fixture also checks that clearing the inner saved RAX leaves the outer saved RAX and slot intact. For any finite sequence of interruptions during cleanup, the model proves that a final uninterrupted pass clears the slot and every registered frame when its store count includes all newly delivered frames. A pass one frame store short can leave a true Boolean in the oldest frame. Neither the proof nor the probe establishes that the OS exposes every copy for erasure. See [Windows exception dispatch](https://learn.microsoft.com/en-us/windows/win32/debug/exception-dispatching) and [Linux signal delivery](https://man7.org/linux/man-pages/man7/signal.7.html). Admission for live credentials still requires a processor-specific latency and speculation argument and protected handling of saved register contexts on both hosts. Forge does not admit native secrets on the strength of these models.

### Toolchain setup

Solver-backed checking requires Windows or little-endian Linux x86-64 or AArch64 with seccomp support. Before compiling Forge, set `FORGE_TRUSTED_Z3` to the absolute path of an authenticated Z3 executable and `FORGE_TRUSTED_Z3_SHA256` to its independently verified SHA-256 digest. The toolchain distributor must protect the executable, parent directories, and libraries from project writes.

For bootstrap builds and differential tests, pin the actual Rust compiler executable using `FORGE_TRUSTED_RUSTC` and `FORGE_TRUSTED_RUSTC_SHA256`. Set `FORGE_NATIVE_SYSROOT` and `FORGE_NATIVE_LINKER` to absolute paths and set `FORGE_NATIVE_LIB_DIRS` to the ordered platform path list of SDK library directories. On Windows MSVC this typically includes the MSVC, Windows SDK UM, and UCRT library directories for the target architecture.

Measure the independently authenticated installation with `forge toolchain-id <sysroot> <linker> [library-directory ...]`. Embed the result as `FORGE_NATIVE_TOOLCHAIN_SHA256` when compiling the distributed Forge binary. An initial Forge build can run the measurement before pins are provisioned. The installation must stay protected throughout compilation. Linux artifact publication requires hard-link support.

With the pins configured, run `cargo run --offline -- build examples/hello.mai -o hello.exe` on Windows. Use `hello` as the output filename on Linux. The resulting executable prints `42`.

### Rechecking a call-bound certificate

Save stdout from `forge --json check main.mai` and pass the file to `forge verify-calls main.mai record.json`. Replay starts from the supplied entry path, admits its imports again, and checks their recorded paths, digests, offsets and import edges. It rebuilds the call sites from syntax and checks the supplied ranks and budgets directly, without invoking Z3, the type checker, or the bound generator. It shares Forge's source admission, parser, call-site traversal and inequality checker. The certificate is unsigned and tied to the recorded project paths. The only replay claim is `call-bounds-verified`. Other fields in the record, including the original verification outcome and trusted operations, are outside that claim.

For each declaration $f$, let $S_f$ be the multiset of syntactic user-function calls in its body, including both branches. A certificate assigns a rank $r_f$ in $[1,64]$ and a bound $b_f$ in $[1,10^6]$. Every call to $g$ in $S_f$ must satisfy $r_f < r_g$, and $b_f$ must be at least one plus the sum of the callee bounds over $S_f$. Strictly increasing ranks bound stack depth. Induction from the greatest rank bounds total invocations because each syntactic site executes at most once per invocation in the current loop-free grammar.

The [Coq call-bound model](proofs/CallBounds.v) proves that every finite execution prefix fits the initial invocation budget and every active call chain has at most 64 frames, assuming each scheduled invocation satisfies the charging and rank conditions. The correspondence between Forge's syntax, actual call sites, and the model's scheduled children remains a trust assumption.

### Rechecking integer return refinements

Successful JSON checks include `interval_evidence`. Run `forge verify-intervals main.mai record.json` to validate the source manifest and recompute that evidence without the SMT solver. The `proved` map records an inclusive return interval per function declaration offset. The `uncovered` list names every other function by offset. Replay fails on altered evidence or empty coverage. A successful replay can have partial coverage.

Replay requires unique, non-reserved function and type declarations within each module, distinct parameter names within each function, and inhabited `u16` refinements. It checks these prerequisites across all admitted modules, including those with uncovered functions. The record is unsigned. The `listed-intervals-verified` outcome establishes only the listed arithmetic and return claims for the captured sources. Use `forge check` for full source validity.

The rule covers pure straight-line functions over public integers with literal, parameter, local binding and arithmetic expressions. Assuming the declared input refinements, each intermediate must fit `u16`, division and remainder require a positive divisor throughout its inferred interval, and every value in the final interval must satisfy every declared return comparison. Input exclusions count when checking that a refinement has a value. The inferred range still includes excluded inputs, even at its endpoints. Guards, calls, correlation between operands, secrets, resources and trusted returns are outside this certificate rule.

Generation and replay use the same Rust interval algorithm. The record contains final ranges. An independently implemented checker for explicit derivations remains future work. The [Coq interval model](proofs/Intervals.v) proves that a valid modeled interval derivation implies successful evaluation and a result satisfying the return conditions. Parsing, mapping names to declarations, constructing the starting interval environment, and the correspondence between Rust acceptance and a valid derivation remain trusted. To check the model, compile `PublicIntegers.v` and then `Intervals.v` with `coqc`, and run `coqchk Intervals`.

### Evaluation and translation of native integer programs

Let $E$ map resolved local declaration IDs to integers in $U = [0,65535]$. Write $E ⊢ e ⇓ v$ when expression $e$ evaluates to $v$. The following rules define the successful executions of the current native subset.

| Expression or block | Evaluation rule |
| --- | --- |
| Constant or local | An integer literal denotes its value in $U$. A local with ID $i$ denotes $E(i)$. |
| Binary expression | Evaluate both operands left to right. Compute the mathematical sum, difference, product, floor quotient or remainder. Division and remainder require a nonzero divisor. The result must belong to $U$. |
| Call | Evaluate arguments left to right in $E$. Evaluate the body of the resolved callee in a fresh environment mapping its parameter IDs to those values. The body's result is the call result. |
| Binding | Evaluate the initializer in the current environment. Extend the environment with the result under the binding's ID before evaluating the rest of the block. |
| Conditional | Compare the local's mathematical value with the full unsigned guard literal. Evaluate only the chosen arm in the current environment. |
| Return and entry | A return yields its expression's value. The executable invokes the designated entry without arguments and prints its result as a decimal line. |

The [Coq integer semantics](proofs/PublicIntegers.v) defines evaluation of this subset over bounded integer values, explicit local environments, and a resolved function table. To check the models independently with Coq 8.20, run `coqc CallBounds.v`, `coqc PublicIntegers.v`, and `coqchk CallBounds PublicIntegers` from the `proofs` directory. Forge does not require Coq to build a program.

For programs translated to Rust, a separate recognizer consumes the complete generated Rust source against the verified native representation. It checks declarations, parameter and local identities, operands, checked arithmetic methods, calls, comparisons, branch order and the entry wrapper. Unexpected or trailing bytes fail the build. The validation boundary ends at Rust source. Instruction selection, optimization, linking, and machine execution remain trusted bootstrap steps. Correspondence between the Coq semantics and the Rust implementation has no machine-checked soundness proof.

### Public x86-64 instruction model

The initial [x86-64 instruction model](proofs/X64Public.v) covers one unprefixed five-byte `MOV EAX, imm32` instruction carrying a public `u16`. The immediate is little-endian. The write zero-extends into RAX, advances RIP by five bytes and preserves flags, other registers, and memory. The model assumes a successful instruction fetch in 64-bit user mode and a valid next instruction address. It makes no timing claim. In this model, every accepted byte sequence writes the expected public result, and every encoded public word passes the check. Run `coqc X64Public.v` and `coqchk X64Public` to verify these theorems. When the verified program consists of a single zero-argument entry with no bindings and a literal return, Shaper encodes this instruction and Council decodes its entire byte sequence against the verified return value. A mismatch stops the build. Shaper directly constructs a PE32+ or position-independent ELF64 executable. Its fixed startup calls the result leaf, formats the unsigned word in at most five decimal digits, appends a newline and writes the line to standard output. A failed or short write exits with an error. Council checks the complete image against a fixed loader layout, decodes the entry and leaf instructions, resolves branches and calls, and checks stack and output locations against the startup rule. On Windows the only allowed imports are GetStdHandle, WriteFile and ExitProcess from KERNEL32.dll. On Linux the only system calls are write and exit. The loader, processor, OS interfaces, SHA-256, source admission and Council implementation remain trusted. The [decimal loop model](proofs/Decimal.v) proves that a public word takes one through five digits, that each digit fits the decimal alphabet, and that decoding the digits recovers the word. The full runtime recognizer has no machine-checked correspondence proof. Compile the model with `coqc Decimal.v` and check it with `coqchk Decimal`.

### Native build records

Shaper computes the expected value of each closed public entry with checked arithmetic. For a literal-addition chain, Council matches a postfix derivation against the resolved expression and checks the emitted instructions. For a general closed public machine function, Council replays the resolved program and the decoded machine instructions independently. Rule 2 remains readable for previously emitted folded arithmetic proofs. Immediate addition reports the x86-64-public-add boundary. Folded forms report x86-64-literal-program. The embedded Inscription starts at the next 4096-byte file boundary after the original image, outside the loadable segments and sections. Its 24-byte header starts with the ASCII bytes MAIINSCR, then one byte each for envelope version, language model, machine model (all 1), proof rule (1 for a literal, 2 for arithmetic, 3 for a closed public program, 4 for a hosted entry, 5 for public native addition, 6 for a closed public machine function), target (1 for Windows x64, 2 for Linux x86-64), and scope (2 for public, 3 for hosted). A little-endian public u16 result and u64 original file length follow. The final 32 bytes are SHA-256 over all preceding bytes including the header and zero padding. For rules 2 and 5 the zero padding is followed by the derivation before the header. Each literal is byte zero followed by a little-endian u16. Bytes 1 through 5 mean add, subtract, multiply, quotient and remainder. Each step must have both operands and a defined u16 result. Replay bounds the file at 1 MiB, checks the digest and validates the machine program against the recorded public result. Publication replays from the measured handle and compares the claim to the verified source entry. The digest provides integrity. Publisher identity and the identity of an independently supplied source require separate evidence.

Rules 3 and 6 carry the canonical compact JSON encoding of the resolved public entry ID and function table. Council treats this as untrusted syntax. It checks signatures, scopes, operand types, both conditional arms and the acyclic call graph, then evaluates the selected entry using checked arithmetic and isolated call frames. Its conclusion is the public result of that entry. Source admission still verifies source contracts. Replay bounds evidence to one million bytes, JSON nesting to 96, call graph height to 64 and evaluation to one million steps with nesting at most 96. Exceeding a budget fails the build or replay. The evidence includes public code and constants from all included functions.

Rule 6 reports the x86-64-public-machine boundary. Shaper lowers resolved functions to basic blocks with virtual registers, call operands and explicit return or branch terminators. It inlines acyclic calls and allocates simultaneously live public values to volatile R10D and R11D, spilling to eight four-byte scratch slots reserved by the startup caller as needed. EAX, ECX and EDX serve as arithmetic working registers. It emits at most 512 bytes and leaves the stack pointer unchanged. Programs outside these encoding bounds can use rule 3 only for a closed public entry whose result Council independently establishes. The protected input uses a separate typed parameter and a consuming destruction terminator in the same function representation. Only the hosted rule accepts that combination.

Council decodes the complete public leaf independently. It checks every branch destination, every stack displacement, and register and slot initialization along both arms. It then executes the decoded instructions for the sole admitted closed invocation, enforcing defined word arithmetic and checking the return against semantic replay. This establishes the observable result and bounded machine effects for that entry. General external-input equivalence, separate native call frames and live secret arithmetic remain outside this rule.

Rule 4 binds the hosted entry, target ABI, public result and a versioned lifetime derivation. After the page padding, `MAIHOST` and bytes 2, 1, 2, 3, 4 identify version 2 of the acquire/clear/return contract. Four bytes record the x86 pointer and extent register indices, the offset immediately after the clearing loop, and the offset of RET. Council reconstructs these fields from the validated leaf and rejects a mismatch even if the digest is recomputed. The hosted JSON verification receipt names the observation model and reports the payload registers, authorized disclosures and secret-operand timing qualification. Up to 1024 step bytes follow. Codes 1 and 2 move a protected word and Boolean respectively. Codes 16–21 consume a word in a total integer comparison. Codes 32 and 33 consume a Boolean in equality or inequality. Each comparison leaves one protected Boolean. The terminal rule destroys the live slot. The rule is parametric in public operands and records no credential. Council checks both entry points, the fixed loader layout, the exact clearing loop, the public return and the derivation. Publication also matches the derivation to the admitted source. A valid Inscription alone grants no input authority.

Run `forge verify <executable>` to replay an Inscription without the source, execution or a solver. Unknown scopes, malformed files, missing evidence and Rust bootstrap programs fail verification. `forge build <file.mai>` chooses a sibling executable by default. An existing destination fails publication.

A successful `forge --json build` emits one unsigned `forge.native-build.v1` record. Module index zero is the entry. Each module records its canonical path, SHA-256 digest of the parsed bytes, and import aliases mapped to module indices. The record includes the executable digest before publication. Bootstrap records additionally include the generated Rust digest, Forge and rustc executable digests, and the configured solver pin. A solver pin identifies the configured tool even for a build without a solver query. Independent reproduction still depends on the linker, sysroot, compiler libraries, operating system, and protected build environment.

Bootstrap builds measure the pinned sysroot's bin and lib trees, the executable linker's directory (including its helpers), and the ordered SDK library directories. The build record carries the resulting native_toolchain_sha256. Forge supplies explicit sysroot and linker arguments, clears inherited environment variables and uses the staging directory for subprocess working and temporary files. Toolchain and staging directories must remain protected for the entire build. Host OS libraries, registry configuration, and any implicit target-specific driver inputs outside the measured trees remain trusted.

### Review boundaries and compilation limits

Source admission compares the resolved pathname of the opened handle with the expected canonical path. Authorization covers the captured bytes and import graph. Replacing a file with identical bytes at that path preserves content authorization.

Forge limits a checked project to 1 MiB of source, 128 modules, and 65,536 tokens. Solver requests share a 60-second verification deadline, 512 requests and 8 MiB of serialized input, with a 256 KiB per-request ceiling. Compilation runs in a 2 GiB Windows job or with a 4 GiB Linux process address-space ceiling. The current native compiler deadline is 60 seconds. These are compiler execution limits. Exhaustion rejects the operation. Native staging uses an owner-only Unix directory or a protected owner-and-system Windows ACL. On Linux and Windows publication uses the open measured file. A process with the build user's own privileges, or authority to replace trusted ancestors, remains inside the build trust boundary.

Forge authenticates Z3 for each launch. Linux launches through the measured descriptor and requests termination on parent death. Windows holds the executable open against writes and deletion. The loader, dynamic libraries, kernel, and tool installation remain trusted. Resource containment leaves host-user filesystem authority; on Windows the Job Object also leaves host-user network authority. Linux restricts new sockets and selected cross-process syscalls. A hostile solver running under the same identity requires additional OS isolation.

Successful `forge --json check` commands emit a `forge.check.v1` record on stdout. The outcome is `verified` or `verified-with-trusted-assumptions`. The latter includes each site that trusts a return refinement. Failed checks emit diagnostics on stderr with the `rejected` outcome.
