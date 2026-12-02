# Mairon Language Specification (v0.1 Draft)

> *"Order, coordination, and mathematical certainty—forged into native code."*

---

## 1. Philosophy & Threat Model

**Mairon** is a compiled, statically verified systems programming language designed to eliminate entire classes of software vulnerabilities at compile time while retaining modern native execution speeds on standard hardware (x86_64, ARM64).

### 1.1 In Scope (Compile-Time Guarantees)
* **Spatial & Temporal Memory Safety:** Zero buffer overflows, use-after-free, double-free, or null-pointer dereferences.
* **Deterministic Resource Cleanup:** Zero memory, file descriptor, or socket leaks via linear ownership—without a Garbage Collector.
* **Mathematical Invariants:** Arithmetic safety (no division-by-zero or unintended integer overflow) and domain constraints enforced via SMT-backed refinement types.
* **Capability Isolation:** Complete elimination of unauthorized side effects (e.g., third-party libraries secretly accessing the network or filesystem).
* **Side-Channel Hardening for Secrets:** Constant-time execution and automatic memory zeroization for sensitive values wrapped in `Unseen<T>`.

### 1.2 Out of Scope
* **Global CPU Cache Disabling:** Mairon does not disable CPU caches or speculative execution globally, preserving native hardware performance.
* **Physical Hardware Attacks:** Fault injection (e.g., Rowhammer), cosmic radiation, and physical power/EM side-channels on shared multi-tenant silicon.
* **Business Specification Errors:** Mairon proves that code conforms to its mathematical types and contracts; it cannot verify that a human-authored contract matches business intent.

---

## 2. Lexical Structure & File Extensions

* **Source File Extension:** `.mai`
* **Build & Toolchain CLI:** `forge` (`forge check`, `forge build`, `forge test`)
* **Comments:** Single-line `//` and block `/* ... */`
* **Raw Identifiers:** Reserved keywords may be used as domain identifiers using the `r#` prefix (e.g., `let r#shadow = 10`).

### 2.1 Reserved Keywords
```text
fn        let       mut       type      linear    resource
where     if        else      match     return    for
in        while     true      false     shadow    import
pub       struct    enum      trait     impl
```

---

## 3. Type System & Automated Proofs

### 3.1 Primitive Types
* **Unit:** `Unit` (written `()`)
* **Booleans:** `Bool` (`true`, `false`)
* **Machine Integers:** `i8`, `i16`, `i32`, `i64`, `isize`, `u8`, `u16`, `u32`, `u64`, `usize`
* **Arbitrary-Precision Math Integer (Proof-Only / BigInt):** `Int`
* **Floating Point:** `f32`, `f64`
* **Text:** `String` (UTF-8 guaranteed), `char`

*(Note: Integer overflow in debug and release builds is treated as a compile-time proof obligation unless explicitly using wrapping/saturating methods.)*

### 3.2 Refinement Types
The design allows a type to be constrained with a boolean predicate using `where`. The prototype translates its supported `u16` refinements to SMT-LIB integer formulas and checks them with a local Z3 executable. A parameter assumption includes the primitive range. A literal assumption uses its exact mathematical value so an out-of-range literal cannot wrap before verification.

```mairon
type NonZero = i64 where self != 0
type Port = u16 where self >= 1 && self <= 65535
type Percentage = f64 where self >= 0.0 && self <= 100.0
```

* Refinement checks carry **zero runtime overhead**; once proven at compile time, the predicate is erased during code generation.
* Forge accepts an obligation only if the assumptions together with the negated requirement are unsatisfiable. A satisfiable obligation produces a counterexample. An unknown result, timeout, or solver failure prevents successful verification.

---

## 4. Memory & Resource Ownership

Mairon uses **Affine Types** by default for memory values and **Linear Types** for system resources.

### 4.1 Affine Values (At-Most-Once Use)
* Every value has a single owner. Assigning or passing a non-copy value moves ownership.
* Immutable borrows (`&T`) and exclusive mutable borrows (`&mut T`) follow strict lexical lifetimes, preventing data races at compile time.

### 4.2 Linear Resources (Exactly-Once Use)
Types declared with `linear resource` **must be explicitly consumed** before leaving scope. Dropping or forgetting a linear resource is a compile-time error.

```mairon
linear resource FileHandle

fn read_config() -> Result<String, IoError> ! {Disk} {
    let file = Disk.open("config.mai")?
    let content = Disk.read_all(&file)?
    Disk.close(file) // Required: omitting this causes a compile error
    return Ok(content)
}
```

---

## 5. Algebraic Capabilities (Effect System)

The prototype checks capability declarations on direct calls within a single file. Every capability declared by the callee must appear in the caller's signature. It also checks each argument against the corresponding parameter refinement and the returned value against the caller's result type. Standard-library I/O operations and module-level approvals remain planned.

All functions in Mairon are **pure by default**. A pure function cannot mutate external state, read the clock, generate random numbers, or perform I/O.

Side effects must be explicitly declared in the function signature using `! { ... }`:

```mairon
// Pure function: guaranteed deterministic, zero external access
fn add(a: i64, b: i64) -> i64 {
    return a + b
}

// Effectful function: explicitly granted Network and Console capabilities
fn fetch_status(url: String) -> Result<u16, NetError> ! {Network, Console} {
    Console.log("Connecting...")
    return Network.get_status(url)
}
```

### Standard Capability Hierarchy
* `{Console}` — Standard input/output (`stdout`, `stderr`, `stdin`)
* `{Disk}` — Filesystem reads and writes
* `{Network}` — TCP/UDP sockets, DNS, HTTP
* `{Clock}` — System time and monotonic timers
* `{Random}` — Cryptographic and pseudo-random number generation
* `{Env}` — Environment variables and process arguments
* `{Shadow}` — Unverified hardware/FFI operations

---

## 6. Secret Protection (`Unseen<T>`)

To defend against cache-timing side channels and accidental memory exposure without slowing down normal code, Mairon provides the built-in wrapper type **`Unseen<T>`** (aliased in the standard prelude as **`Secret<T>`**).

```mairon
pub type Secret<T> = Unseen<T>
```

### Compiler Guarantees for `Unseen<T>`
1. **Constant-Time Discipline:** Values inside `Unseen<T>` cannot be used in conditional branches (`if`, `while`, `match`) or as array/slice indices. Equality checks (`==`) compile strictly to constant-time bitwise comparisons.
2. **Leak Prevention:** `Unseen<T>` does not implement formatting, serialization, or logging traits, preventing accidental exposure over `{Console}` or `{Network}`.
3. **Zero-on-Drop:** When an `Unseen<T>` reaches the end of its lifetime, the compiler emits volatile memory-scrubbing instructions to overwrite its RAM with zeros before freeing.

---

## 7. The Escape Hatch (`shadow`)

When interfacing with raw hardware registers, inline assembly, or external C libraries (FFI) where static proof is impossible, developers must isolate unverified operations inside a **`shadow { ... }`** block.

* By default, `forge check` and `forge build` reject every `shadow` block in the application and its included dependencies. This rule applies to parsed blocks. Comments, strings, and raw identifiers such as `r#shadow` are ordinary source text.
* Only the root application's build configuration may approve an individual module for `shadow`. Dependencies cannot approve themselves, and Forge provides no blanket override.
* Even in an approved module, every function containing a `shadow` block must explicitly declare the `Shadow` effect. Only the block bypasses SMT refinement verification and linear resource checks. The developer is responsible for upholding those invariants there.
* Forge reports the file and source location of each rejected block. When a build uses approved blocks, its output lists their modules and source locations so reviewers can inspect the trusted operations directly.

Implementation status: the prototype parser rejects `shadow` blocks as unsupported syntax, so they also fail `forge check`. Module approvals, effect verification, and trusted-block reporting are planned.

```mairon
fn raw_ffi_call(ptr: usize) -> i32 ! {Shadow} {
    shadow {
        return external_c_init(ptr)
    }
}
```

---

## 8. Compilation Pipeline

The current prototype implements `forge lex`, `forge parse`, and `forge check` for the [subset described in the README](README.md#project-status), including direct-call capability checks and Z3-backed refinement proofs. Native code generation is planned for v0.3.

The intended pipeline follows.

1. **Frontend (`forge parse`):** Lexes and parses `.mai` source files into a typed Abstract Syntax Tree (AST).
2. **Verification Engine (`forge check`):**
   * Runs borrow and linear resource analysis.
   * Verifies capability propagation (`! { ... }`).
   * Generates verification conditions and dispatches them to Z3.
3. **Backend (`forge build`):** Erases refinement predicates and lowers the verified Intermediate Representation (IR) to native machine code via **Cranelift** (fast debug builds) or **LLVM** (optimized release builds).
