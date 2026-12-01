# Mairon

> *"Order, coordination, and mathematical certainty—forged into native code."*

**Mairon** is a compiled, general-purpose systems programming language designed to eliminate entire classes of software vulnerabilities at compile time without sacrificing modern runtime performance.

By combining **SMT-backed Refinement Types**, **Linear Resource Ownership**, and **Capability-Based Effects**, Mairon proves that your code obeys its mathematical invariants before a single machine instruction is ever executed.

---

### Core Pillars

1. **Refinement Types (Automated Proofs):** Express mathematical constraints directly in your types (e.g., `Int where self != 0`). An embedded SMT solver verifies your logic at compile time with zero runtime overhead.
2. **Linear Resources (Zero Leaks, Zero GC):** Memory, file handles, and network sockets are tracked linearly—guaranteeing deterministic cleanup and freedom from memory corruption without a garbage collector.
3. **Algebraic Capabilities (No Hidden Side Effects):** Functions are pure math by default. Any interaction with the outside world (`{Network}`, `{Disk}`, `{Clock}`) must be explicitly declared in the function signature.
4. **Explicit Escape Hatches:** Low-level hardware or FFI operations that step outside mathematical verification must be isolated inside explicit `shadow { ... }` blocks.

Refer to **[Mairon Language Specification (`SPEC.md`)](SPEC.md)** for detailed syntax, threat models, and roadmap milestones. 

---

### Example

```mairon
type Port = Int where self >= 1 && self <= 65535
linear resource Socket

fn connect(host: NonEmptyString, port: Port) -> Result<Socket, NetError> ! {Network} {
    let sock = Network.open(host, port)?
    return Ok(sock)
}
```

---

### Roadmap

- [x] Repository & dual-license foundation
- [x] **v0.1 [Mairon Language Specification](SPEC.md):** Formalize core syntax, refinement rules, and capability model
- [ ] **v0.2 (Prototype Verifier):** Rust-based lexer, parser, and Z3 SMT typechecker (`forge check`)
- [ ] **v0.3 (Native Codegen):** Compile verified AST to native binaries via Cranelift / LLVM
- [ ] **v0.4 (Standard Library):** Core linear I/O, networking, and verified data structures

---

## License

Licensed under either of [Apache License, Version 2.0](LICENSE-APACHE) or [MIT license](LICENSE-MIT) at your option.
