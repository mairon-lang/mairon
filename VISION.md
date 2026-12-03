# Mairon — Language Vision

> Security is an invariant of the language, not an optional feature or a responsibility delegated to the programmer.

## 1. Purpose

Mairon is intended to be a general-purpose, natively compiled systems programming language in which accidental security vulnerabilities are impossible wherever technically achievable.

A beginner or an autonomous coding agent should be able to implement ordinary application functionality without being a cybersecurity expert. Rather than relying on the author to remember security practices, Mairon must make secure operations the natural way to express a program and reject implementations that violate mandatory security properties.

The ambition extends beyond memory safety. Mairon aims to prevent vulnerabilities involving arithmetic, resources, concurrency, external authority, confidentiality, integrity, authentication, authorization, protocols, cryptography and software dependencies.

The ultimate objective is to approach the strongest achievable assurance for software, without claiming unconditional security against every conceivable attack. All guarantees must have precise semantics, a defined scope and explicit trust assumptions.

This document defines the long-term direction and governing design principles. It is not a description of currently implemented features, a grammar, or a release roadmap. `SPEC.md` defines language semantics, supported behavior and implementation boundaries. Proposed mechanisms here are objectives until the implementation establishes them.

## 2. Non-negotiable principles

1. **Secure by design.** Security properties belong in language semantics and the surrounding execution architecture.
2. **Secure by default.** No developer must remember to enable a mandatory protection.
3. **Secure by construction.** Prefer representations and operations that cannot express invalid states or unauthorized behavior.
4. **Fail closed.** Missing, invalid, inconclusive or exhausted verification is failure, not permission to proceed.
5. **One universal security model.** All programs inherit the same baseline security requirements. There are no domain-specific security profiles or ordinary options for weakening verification.
6. **Least privilege and zero trust.** Application code, dependencies, external data and coding agents receive no implicit authority. Trust must be justified, scoped and explicit.
7. **Security monotonicity.** Ordinary application code cannot weaken established protections or grant itself additional authority. Changes to trusted policy require separately authorized action.
8. **Defense in depth.** Use independent protections where they materially strengthen assurance; do not remove a working protection merely because another mechanism is intended to prevent the same failure.
9. **Evidence over claims.** State only the guarantees that are actually established, and distinguish proofs, runtime enforcement, trusted assumptions and testing.
10. **Accessibility.** The secure path should be the simplest ordinary path. Verification must be designed for humans and coding agents, not solely for formal-methods specialists.

## 3. Universal security, not security profiles

A web service, financial application, embedded system and desktop program should benefit from the same fundamental security rules. The applicability of a rule may depend on the operations a program performs, but its strength must not depend on a selected security profile.

Applications naturally differ in their intended functionality, resources, owners, recipients and permitted actions. Mairon must accommodate these differences through universal language mechanisms, including types, capabilities, authorization and verifiable contracts. Application-specific requirements may strengthen or specialize the restrictions imposed on a program, but must never weaken the mandatory security guarantees of the language. No application category shall receive a weaker security standard.

Build, check and test operations may serve different purposes, but they must not provide escape routes from mandatory security. Experimental compiler tooling must not issue ordinary certified artifacts when required verification has been skipped. Verification outcomes describe what was established; they are not user-selectable assurance levels.

## 4. Verification and enforcement

Forge should establish required security properties automatically wherever possible, using sound static analyses, type rules and mathematical verification. The compiler must never interpret an inability to find a counterexample as a proof of safety.

Not all properties can be decided statically. Mandatory runtime enforcement is acceptable when the compiler can establish that every relevant execution is subject to the enforcement, that the protected property holds, and that failures are handled without violating required invariants. A checked operation is not a weaker security profile. Unchecked execution is not an acceptable fallback.

Mairon should prefer simple, auditable verification mechanisms when they suffice, and more expressive proof systems when necessary. Automatic inference, modular contracts, compositional reasoning and actionable counterexamples should minimize the need for manual proof annotations.

Resource exhaustion, solver uncertainty, unsupported semantics and missing evidence must prevent successful verification of the affected operation. Verification must remain sound even when this requires conservatively rejecting a safe program. Improving acceptance of safe programs is a usability objective, not a justification for accepting unproven ones.

## 5. Long-term security properties

The following objectives apply to every supported feature for which the property is relevant. They do not imply that all objectives are implemented today.

### 5.1 Memory, resources and computation

- Establish spatial and temporal memory safety, including bounds, lifetimes, initialization and valid references.
- Enforce ownership, borrowing and linear resource lifecycles across calls, returns, errors and cancellation.
- Prevent unintended arithmetic overflow, underflow, invalid conversions and division by zero through proofs or safe checked operations.
- Establish termination where required and enforce resource limits where static bounds are impractical. Support legitimate persistent computation, including servers and event loops, without permitting uncontrolled resource use to violate isolation.
- Prevent data races and address deadlocks, unsafe cancellation, check/use races and violations of transactional invariants through suitable concurrency and synchronization abstractions.

### 5.2 Information flow and external input

- Track confidentiality, integrity and provenance as distinct properties. Default application data to restricted disclosure unless public release is established by its intended contract or authorized origin.
- Treat external input as untrusted. Validation establishes specific predicates; it does not erase provenance or grant arbitrary trust.
- Propagate security classifications through values, expressions, control flow, errors, composite structures, calls and observable effects.
- Prevent unauthorized direct and indirect disclosure, including through logging, serialization and persistent writes, within an explicitly defined observation model.
- Require scoped authority for declassification and endorsement. Ordinary casts or annotations must not manufacture this authority.
- Integrate `Unseen<T>` and other secret-handling mechanisms with the broader information flow model. Pursue constant-time execution and zeroization for sensitive operations with guarantees stated at the appropriate machine and threat-model level.

### 5.3 Authority, authentication and authorization

- Distinguish an effect (what may occur), a capability (authority to perform it), and authorization (the basis for granting that authority).
- Require unforgeable, scoped capabilities for external operations. A declaration of an effect must not grant filesystem, network, process or other ambient privileges.
- Make restriction and safe delegation natural; prevent capabilities from expanding their own authority.
- Represent authentication and authorization evidence through protected abstractions rather than freely constructible flags. Bind evidence to the relevant principal, operation, resource and policy context.
- Enforce application-defined ownership, access control, tenant isolation and state invariants using a common security model. Use mandatory runtime checks for changing external state, revocation and other dynamic conditions.

### 5.4 Secure interfaces and protocols

The standard library and ecosystem must make ordinary insecure API usage unrepresentable or reject it. This includes structured SQL and command interfaces, context-aware output encoding, scoped filesystem access, validated decoding, authenticated transport, secure randomness, password hashing and authenticated encryption.

Use protocol and typestate abstractions to require valid operation sequences, such as authentication before protected operations. Prevent known cryptographic misuse through appropriate types, resource lifecycles and approved primitives. Preserve explicit trust boundaries when communicating with external systems.

A new general-purpose escape hatch must not be introduced simply to make a secure API easier to implement or an existing insecure convention easier to port.

### 5.5 Application invariants and dependencies

Support machine-checkable contracts for application-specific requirements, including relational invariants, transactions and access policies. Provide reusable, verified abstractions so common requirements do not have to be reinvented by each author.

Dependencies must inherit the same security rules as application code. They must not approve themselves, introduce ambient authority or conceal unverified operations. Progress toward verifiable package provenance, proof-carrying dependencies, isolated build execution and reproducible artifacts as the ecosystem matures.

## 6. Trust boundaries and exceptional operations

Some operations, notably hardware interfaces and foreign code, cannot initially be verified by ordinary language mechanisms. Mairon's `shadow` mechanism exists for exceptional, explicitly authorized trust boundaries, not as a routine way to satisfy a difficult proof obligation.

Unverified operations must be narrowly scoped, rejected by default, bound to the reviewed code and authorization, and visible in verification results. Ordinary developers, dependencies and coding agents must not be able to approve their own exceptions. Surrounding type, ownership, information flow and authority protections must remain in force unless a specifically authorized trusted interface establishes an explicitly stated exception.

Distinguish properties established without such assumptions from properties that depend on trusted operations. A successful check with trusted assumptions is not evidence that those assumptions are true. Improve the precision and traceability of trusted assumptions as the verification architecture evolves.

The trusted authority for security-sensitive decisions must be separate from ordinary application code. Application authors may express intent and request permissions, but code must not gain the authority to approve those requests simply by compiling successfully.

## 7. Forge must practice security by construction

The compiler itself must follow the principles it enforces. Maintain explicit admission, resolution, verification and code-generation boundaries. Backends must accept only appropriately verified representations; security metadata and proof evidence must remain bound to the exact program compiled.

Every new operation must have defined semantics and security rules before it becomes executable. Verification and execution must agree on types, operators, control flow, ownership and observable behavior. Unsupported operations must fail closed.

Establish increasingly rigorous evidence through adversarial regression tests, independent reference semantics, differential execution, exhaustive finite-domain tests, generated programs, fuzzing and mutation testing. Test both acceptance of safe programs and rejection of unsafe programs. Tests are evidence of implementation behavior, not a substitute for soundness proofs.

Long-term objectives include machine-checked language semantics and soundness arguments, independently checkable proof certificates, verified compilation or independent translation validation, and verifiable artifact provenance. A verified representation, a successful solver response and a compiler written in a safe language are not by themselves proof of compiler correctness.

## 8. Progressive reduction of the trusted computing base

Early development may explicitly trust established external components, including the Rust compiler and libraries, native linker, SDK, Z3, protected build environment, host operating system and hardware. These assumptions must be documented, and Mairon's own interfaces to those components must preserve the security properties it claims under those assumptions.

Prioritize the soundness, semantics, security mechanisms, standard library and usability of Mairon over prematurely replacing or independently verifying temporary bootstrap infrastructure. Avoid disproportionate hardening of components that the project intends to remove, provided their trust assumptions remain valid. This does not excuse a defect in Mairon's own enforcement or permit accepting attacker-controlled components as trusted.

Self-hosting is a major long-term milestone: Forge should ultimately be implementable in Mairon and build without Rust. Develop native infrastructure and replace external compiler libraries, linker and SDK dependencies where practical. Self-hosting alone does not establish compiler correctness, eliminate the initial bootstrap trust problem, or remove external dependencies that remain in use.

As maturity justifies the investment, progressively reduce remaining trust through independently checked proofs, verified or validated native compilation, reproducible and independently validated bootstrapping, and smaller trusted execution components. A verified host environment and hardware-level assurance may be explored later; they are not prerequisites for developing the language today.

## 9. Development for humans and autonomous coding agents

Mairon should enable ordinary developers and agents to concentrate on intended functionality. Secure standard-library interfaces, useful inference and verified abstractions should make ordinary code straightforward without requiring detailed knowledge of exploit classes or theorem proving.

Forge diagnostics should explain the violated property, relevant types and authority, source location, and counterexample when available. They should be machine-readable and recommend satisfying the requirement rather than disabling it.

Coding agents are subject to the same security rules as human authors. Their ability to edit application code must not imply the ability to weaken policy, approve `shadow`, modify trusted toolchains, forge evidence or publish unverified artifacts as verified. Deployment and build infrastructure must enforce these trust boundaries where needed.

Keep the authoring skill and examples aligned with actual compiler behavior. Never teach a planned feature as available or suggest a verification bypass as a routine repair.

## 10. Native performance and practical expressiveness

Mairon aims to produce efficient native software on mainstream hardware without requiring security to be traded away for performance. Prove and erase redundant checks where their removal is justified; retain necessary runtime enforcement and defensive checks where assurance is incomplete.

Support practical systems programming, including persistent applications, resource management and interaction with the outside world. Prefer sound, composable abstractions over restrictions that unnecessarily exclude useful safe programs. When security and performance genuinely conflict, preserve the mandatory security property and improve the implementation rather than weakening the guarantee.

## 11. Limits and honest guarantees

Mairon is designed for authors who want secure software, not to make all harmful software impossible to write. A general-purpose compiler cannot infer the intended business policy or determine whether arbitrary data ought to be public from its contents alone. It cannot prove that a specification expresses a user's actual intent merely by proving that the implementation satisfies that specification.

Secure defaults, protected classifications, explicit authorization and reusable contracts should minimize accidental policy errors without requiring industry-specific security profiles. Application intent and legitimately granted authority still matter.

A compiler cannot universally guarantee availability against external failure, resistance to every physical or microarchitectural attack, correctness of unmodeled dependencies, or security on a compromised host. Security claims must identify their threat model, observer model, trusted components and enforcement boundaries. Never describe a source-level restriction as a machine-level guarantee without evidence.

The goal is not an unsupported promise of 100% security. It is to eliminate as many classes of accidental vulnerabilities as technically possible and to make every remaining assumption explicit, narrow and progressively reducible.

## 12. Governing development decisions

Evaluate proposed features by asking:

- Can an inexperienced programmer or coding agent accidentally misuse this feature to violate a security property?
- Can the insecure state or operation be made unrepresentable, statically rejected or subject to mandatory sound runtime enforcement?
- Can the implementation, dependency or caller bypass the protection, weaken its policy, or grant itself authority?
- Are the verification semantics and execution semantics consistent, including at trusted boundaries?
- Are the claimed guarantees backed by appropriate evidence, with limitations clearly documented?
- Does this work improve Mairon's own foundations, or does it prematurely optimize temporary trusted infrastructure?

Prefer a smaller sound language over a larger language with superficial guarantees. Do not preserve backward compatibility at the expense of security or architectural correctness during experimental development. Introduce features incrementally, document the actual supported subset in `SPEC.md`, and defer unsupported behavior rather than silently accepting it.

This document is maintained separately by the maintainer. Coding agents must treat it as read-only and must never modify it as part of ordinary development work. Conflicts with the vision must be reported and resolved in the implementation, not by editing this document.
