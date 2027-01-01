# Mairon — Language Vision

> Security is an invariant of the language, not an optional feature or a responsibility delegated to the programmer.

## 1. Purpose

Mairon is intended to be a general-purpose, natively compiled systems programming language in which accidental security vulnerabilities are impossible wherever technically achievable.

A beginner or an autonomous coding agent should be able to implement ordinary application functionality without being a cybersecurity expert. Rather than relying on the author to remember security practices, Mairon must make secure operations the natural way to express a program and reject implementations that violate mandatory security properties.

The ambition extends beyond memory safety. Mairon aims to prevent vulnerabilities involving arithmetic, resources, concurrency, external authority, confidentiality, integrity, authentication, authorization, protocols, cryptography and software dependencies.

The ultimate objective is to eliminate every class of accidental security vulnerability that a programming language and its toolchain can technically prevent, and to completely enforce every security guarantee Mairon establishes. All guarantees must have precise semantics, a defined scope and explicit trust assumptions. A preventable vulnerability must not be declared out of scope merely because preventing it is difficult. The fundamental limits of this objective are defined in Section 13.

This document defines the long-term direction, governing design principles and approved end-state architecture. It is the authoritative home for decisions important to the eventual language and toolchain; do not fragment those decisions across separate vision or architecture documents. It is not a description of currently implemented features, a grammar, or a release roadmap. `SPEC.md` defines language semantics, supported behavior and implementation boundaries. Proposed mechanisms here are objectives until the implementation establishes them.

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
11. **Derive rather than assume.** Neither human authors nor autonomous agents are infallible. Mairon must automatically establish every required guarantee that can be soundly derived from its semantics and available evidence. It must reject unestablished mandatory obligations and explicitly acknowledge what lies beyond its authority. Speculation, probability and partial assurance must never substitute for correctness.

## 3. Universal security, not security profiles

A web service, financial application, embedded system and desktop program should benefit from the same fundamental security rules. The applicability of a rule may depend on the operations a program performs, but its strength must not depend on a selected security profile.

Applications naturally differ in their intended functionality, resources, owners, recipients and permitted actions. Mairon must accommodate these differences through universal language mechanisms, including types, capabilities, authorization and verifiable contracts. Application-specific requirements may strengthen or specialize the restrictions imposed on a program, but must never weaken the mandatory security guarantees of the language. No application category shall receive a weaker security standard.

Build, check and test operations may serve different purposes, but they must not provide escape routes from mandatory security. Experimental compiler tooling must not issue ordinary certified artifacts when required verification has been skipped. Verification outcomes describe what was established; they are not user-selectable assurance levels.

## 4. Verification and enforcement

Forge should establish required security properties automatically wherever possible, using sound static analyses, type rules and mathematical verification. The compiler must never interpret an inability to find a counterexample as a proof of safety.

Not all properties can be decided statically. Mandatory runtime enforcement is acceptable when the compiler can establish that every relevant execution is subject to the enforcement, that the protected property holds, and that failures are handled without violating required invariants. A checked operation is not a weaker security profile. Unchecked execution is not an acceptable fallback.

Mairon should prefer simple, auditable verification mechanisms when they suffice, and more expressive proof systems when necessary. Automatic inference, modular contracts, compositional reasoning and actionable diagnostics must allow application authors to express their intended functionality without being responsible for mathematical proof construction. Insufficient automated reasoning capabilities must be addressed through compiler development rather than mandatory application-level proof annotations.

Resource exhaustion, solver uncertainty, unsupported semantics and missing evidence must prevent successful verification of the affected operation. Verification must remain sound even when this requires conservatively rejecting a safe program. Improving acceptance of safe programs is a usability objective, not a justification for accepting unproven ones.

### 4.1 Deterministic verification and its boundaries

Neither human authors nor autonomous coding agents are assumed to express, implement or verify intended behavior without error.

Information that can be soundly derived from program semantics, types, mathematical relationships, control flow and verified dependencies must be derived automatically wherever necessary to establish the applicable guarantees. Authors must not be required to restate information that Forge can establish independently. Redundant declarations and manually maintained relationships introduce additional opportunities for inconsistency and error.

Application intent that cannot be established from the defined semantics lies outside Mairon's verification scope. Requiring additional representations of that intent does not eliminate the possibility that the author has expressed it incorrectly.

Mairon must not infer application intent through naming conventions, heuristics, statistical likelihood, common programming patterns or other speculative mechanisms. It must not issue speculative correctness warnings, recommend alternative business behavior or qualify successful compilation with uncertainty about what an author might have intended.

Compilation has exactly two outcomes:

- **Accepted.** Every applicable mandatory verification obligation has been established.
- **Rejected.** At least one mandatory verification obligation has been violated or could not be established.

Demonstrated violations and an inability to establish required guarantees must be distinguished accurately through diagnostics. Neither permits successful compilation.

Limitations in verification capability must be addressed through sound improvements to the language and its verification mechanisms or acknowledged as documented limitations. Partial solutions, probabilistic confidence and heuristic acceptance must never substitute for an established guarantee.

Successful compilation establishes precisely the guarantees defined by Mairon, subject to its documented trust assumptions. It makes no claim that an application fulfills unstated intentions or correctly represents external business requirements.

## 5. Long-term security properties

The following objectives apply to every supported feature for which the property is relevant. They do not imply that all objectives are implemented today.

### 5.1 Memory, resources and computation

- Establish spatial and temporal memory safety, including bounds, lifetimes, initialization and valid references.
- Enforce ownership, borrowing and linear resource lifecycles across calls, returns, errors and cancellation.
- Prevent unintended arithmetic overflow, underflow, invalid conversions and division by zero through proofs or safe checked operations.
- Establish termination where required and enforce resource limits where static bounds are impractical. Support legitimate persistent computation, including servers and event loops, without permitting uncontrolled resource use to violate isolation.
- Prevent data races and address deadlocks, unsafe cancellation, check/use races and violations of transactional invariants through suitable concurrency and synchronization abstractions.

### 5.2 Mathematical numerical semantics and representation inference

Mairon's ordinary whole-number types are `natural` and `integer`, representing nonnegative and signed mathematical integers respectively. Their mathematical semantics are independent of machine representation widths.

Every executable numerical value, including intermediate results, must have independently verifiable finite mathematical bounds. These bounds may be explicitly established through refinements and contracts or automatically inferred through sound analysis.

Forge must reject compilation when sufficient finite bounds cannot be established. Inability to prove a bound is not permission to assume one. Unrestricted dynamically growing numerical representations are prohibited.

Shaper automatically selects sufficient and efficient machine representations from established bounds. Council independently validates that representation selection, arithmetic operations, intermediate computations and representation transitions preserve the verified mathematical semantics.

Machine representation limits must never silently introduce wrapping, saturation, truncation or changes to application behavior. Forge identifies unsatisfied verification obligations; determining the intended resolution remains the responsibility of the programmer.

Indefinitely running programs are permitted, provided their numerical state and other applicable resource and security obligations remain soundly bounded or enforced throughout execution.

Externally imposed binary representations, including hardware interfaces, binary formats and calling conventions, must be established through explicit representation contracts independently of ordinary mathematical type semantics.

### 5.3 Language stability and compiler evolution

Mairon's public language design must be guided by its intended long-term mathematical, security and usability objectives rather than temporary limitations of its compiler implementation.

Where mathematical facts can be derived from program semantics and established contracts, their discovery is a responsibility of the compiler. Public syntax must not be introduced merely to compensate for insufficient automated reasoning capabilities.

Forge may conservatively reject safe programs when its current verification capabilities cannot establish their applicable obligations. Such limitations must be addressed through progressively improved analysis, proof discovery and independently verifiable evidence rather than weakened guarantees or unnecessary application-language complexity.

Improvements to compiler reasoning should expand the set of accepted safe programs without requiring application authors to rewrite otherwise valid source code.

Programmers remain responsible for expressing application intent and application-specific contracts. Forge remains responsible for establishing the mathematical facts necessary to verify them.

### 5.4 Inductive verification and indefinite execution

Mairon permits programs to execute indefinitely. Program termination is not a universal prerequisite for security or correctness. Every repeated state transition must preserve all applicable mathematical, ownership, confidentiality, integrity and resource obligations, regardless of the number of iterations executed.

The discovery of inductive invariants, including numerical bounds and mathematical relationships between changing values, is the responsibility of Forge. Programmers express intended application behavior and application-specific contracts; they must not be required to discover, formulate or supply invariants or proof annotations to compensate for limitations in compiler reasoning.

Automatic invariant discovery must operate on the mathematical semantics of program state and state transitions rather than depend on a catalogue of recognized source-code patterns. Mathematical reasoning must be composable, extensible and capable of generalizing across semantically equivalent expressions, control-flow arrangements and implementations wherever the applicable mathematical relationships can be established.

Improvements to Forge must expand its ability to derive mathematical facts across applicable programs through sound mathematical analysis, relational reasoning and automated proof discovery, rather than merely increase the number of individually recognized programming patterns. Specialized mathematical reasoning techniques are permitted where sound, but must not define or restrict the fundamental representation of program control flow.

Mathematical reasoning must compose across abstraction boundaries and structured program state. Forge must be able to establish and preserve applicable relationships among values, their components and successive logical versions through assignments, calls, returns, control-flow joins and repeated transitions. Independently established contracts should support modular verification, with stronger relationships inferred automatically where required and mathematically justified.

Semantic control flow, mathematical proof discovery, independent proof verification and native compilation must remain architecturally distinct. Introducing a new mathematical discovery technique must not require redesigning the semantics or native execution of existing language constructs. Council must independently establish the validity and applicability of discovered mathematical facts regardless of the technique used to discover them.

Inability to establish a required invariant must prevent compilation. Forge must distinguish demonstrated violations from limitations in its current verification capabilities wherever possible. Safe programs that cannot currently be verified should inform compiler development rather than motivate unnecessary additions to public language syntax. Forge must not automatically impose iteration limits, termination conditions, numerical limits or other changes to intended application behavior to make verification succeed.

Indefinite execution must not imply unbounded numerical state or unbounded accumulation of live resources. Applicable numerical representations, live storage requirements and resource lifetimes must remain within independently established contracts.

Shaper must support verified repeated computation through native cyclic control flow, bounded storage reuse and sound optimizations. Council must independently validate initialization, intermediate safety, inductive preservation, exit obligations and correspondence to the actual executable. Inscription must carry independently checkable inductive evidence whose validity does not depend on observing or enumerating every runtime iteration.

Termination, progress and execution-time guarantees may constitute additional verification obligations where required by applicable contracts, but must remain distinct from the universal safety obligations of repeated computation.

### 5.5 Information flow and external input

- Track confidentiality, integrity and provenance as distinct properties. Default application data to restricted disclosure unless public release is established by its intended contract or authorized origin.
- Treat external input as untrusted. Validation establishes specific predicates; it does not erase provenance or grant arbitrary trust.
- Propagate security classifications through values, expressions, control flow, errors, composite structures, calls and observable effects.
- Prevent unauthorized direct and indirect disclosure, including through logging, serialization and persistent writes, within an explicitly defined observation model.
- Require scoped authority for declassification and endorsement. Ordinary casts or annotations must not manufacture this authority.
- Protect ordinary private information through the universal information flow and authority model. Reserve `Unseen<T>` for genuine secrets requiring additional concealment guarantees, as defined in Section 6.

### 5.6 Authority, authentication and authorization

- Distinguish an effect (what may occur), a capability (authority to perform it), and authorization (the basis for granting that authority).
- Require unforgeable, scoped capabilities for external operations. A declaration of an effect must not grant filesystem, network, process or other ambient privileges.
- Make restriction and safe delegation natural; prevent capabilities from expanding their own authority.
- Represent authentication and authorization evidence through protected abstractions rather than freely constructible flags. Bind evidence to the relevant principal, operation, resource and policy context.
- Enforce application-defined ownership, access control, tenant isolation and state invariants using a common security model. Use mandatory runtime checks for changing external state, revocation and other dynamic conditions.

### 5.7 Secure interfaces and protocols

The standard library and ecosystem must make ordinary insecure API usage unrepresentable or reject it. This includes structured SQL and command interfaces, context-aware output encoding, scoped filesystem access, validated decoding, authenticated transport, secure randomness, password hashing and authenticated encryption.

Use protocol and typestate abstractions to require valid operation sequences, such as authentication before protected operations. Prevent known cryptographic misuse through appropriate types, resource lifecycles and approved primitives. Preserve explicit trust boundaries when communicating with external systems.

A new general-purpose escape hatch must not be introduced simply to make a secure API easier to implement or an existing insecure convention easier to port.

### 5.8 Application invariants and dependencies

Support machine-checkable contracts for application-specific requirements, including relational invariants, transactions and access policies. Provide reusable, verified abstractions so common requirements do not have to be reinvented by each author.

Dependencies must inherit the same security rules as application code. They must not approve themselves, introduce ambient authority or conceal unverified operations. Progress toward verifiable package provenance, proof-carrying dependencies, isolated build execution and reproducible artifacts as the ecosystem matures.

## 6. Unseen: permanent protection of genuine secrets

### 6.1 Scope and classification

`Unseen<T>` is the canonical and sole spelling for the protected secret type. Unseen is not a synonym for private information or an optional security level.

Ordinary private information, such as medical records, private messages and account balances, must be protected by the universal information flow, ownership, authorization and capability rules. It may be disclosed to legitimate recipients under those rules. Genuine secrets, such as passwords, private keys, encryption keys, recovery codes and authentication tokens, require additional protection of their underlying representation even while they are being used.

Confidentiality, integrity, provenance and authority remain independent and composable. A secret may also be untrusted; possessing it does not authorize disclosure. Secure standard-library interfaces must classify known secrets automatically and require protected representations for security-sensitive inputs and outputs. The compiler cannot infer the meaning of arbitrary bytes; interfaces and trusted contracts must establish classification at the appropriate boundary. Do not offer weaker alternatives for operations that inherently require Unseen protection.

### 6.2 Permanent protection and authorized use

Ordinary code must never convert an Unseen value into an unprotected value, remove its classification, or weaken its obligations. Confidentiality propagates automatically through derived values, comparisons, composite structures, calls and other computations. A comparison of secrets produces a protected result unless a separately authorized operation establishes a permitted disclosure.

Reuse `bind`, `lend` and `show` and the existing ownership system. Moving, returning or borrowing a secret preserves its protection. Shared borrowing through `show` is not disclosure. Copies are restricted and every permitted copy must remain tracked and protected. Secret arithmetic and other transformations are permitted only when both computational safety and confidentiality are established. Protected selection may be supported when its execution is independently verified to satisfy the observation model.

There is no general-purpose reveal, unveil or unmask operation and no requirement for new secret-specific keywords. Authorized release must be narrowly scoped to the operation, permitted information, recipient and purpose, and must derive from authority independent of ordinary application code. For example, authentication may release an approved authentication result, signing may release a signature, and protected transport may deliver a credential directly to its authorized endpoint without exposing it as an ordinary string. The applicable security and cryptographic contracts must be established; these examples do not grant blanket declassification authority. Logging, ordinary debugging and unrestricted serialization must never expose secrets. `shadow` must not become the ordinary means of using or disclosing secrets.

### 6.3 Machine-level confidentiality and observation model

The governing property is noninterference with explicitly authorized release: executions with the same public inputs and comparable public environment, differing only in permitted secret inputs, must be indistinguishable to unauthorized observers within the defined model, except for information the applicable disclosure contract permits. The formal model must account for nondeterminism, randomness, scheduling and the observer’s capabilities where relevant; cryptographic release requires the appropriate cryptographic security argument, not merely equality of ciphertexts or signatures.

The observation model must address direct and indirect outputs, branches and instruction traces, memory addresses and access patterns, instruction latency, loop counts, allocation and resource consumption, errors, termination, communication patterns, persistent writes, cache effects, and speculative execution as relevant target models mature. Secret-dependent observable execution is prohibited unless the permitted observation is explicitly established by the applicable contract. Constant-time behavior means independence of the modeled observations from secret inputs, not an unconditional promise of identical wall-clock duration under arbitrary external conditions.

The security requirement is architecture-independent. Instruction semantics, leakage models, ABI and host assumptions are target-specific and must be recorded with the evidence. Differences between processor implementations must not be ignored merely because they share an instruction set. Unsupported operations or targets must be rejected when their required confidentiality cannot be established; an unsupported leakage channel is an explicit limitation, not evidence that the channel is safe.

### 6.4 Storage, lifetime and destruction

Unseen protection follows the value throughout its entire machine-level lifetime. Shaper must track secret-bearing registers, stack and heap regions, register spills, temporary copies and runtime transfers. Combine tracked storage with dedicated protected memory where appropriate. No programmer should need to select a storage strategy or remember a clearing operation.

Require automatic zeroization of secret-bearing storage when its lifetime ends, including relevant temporaries and registers, before unauthorized access or reuse. A complete overwrite may satisfy clearing when independently established. Cleanup must cover ordinary returns and supported error and cancellation paths. Optimization must preserve these obligations. Apply appropriate operating-system protections against paging, crash dumps and unintended exposure where required by the supported host model; fail safely if a mandatory protection cannot be provided. Universal in-memory encryption is not required, but may be added automatically where it provides demonstrable protection.

Forge establishes the obligations, Shaper preserves them during compilation, Council independently validates the actual machine instructions and secret lifetimes, and Inscription carries the supporting evidence. Compromised kernels, malicious hardware or firmware, physical extraction, power and electromagnetic analysis, and abrupt loss of execution preventing cleanup remain subject to the explicit limits of the threat model. Do not equate architectural register or memory clearing with erasure of every physical trace.

## 7. Trust boundaries and exceptional operations

Some operations, notably hardware interfaces and foreign code, cannot initially be verified by ordinary language mechanisms. Mairon's `shadow` mechanism exists for exceptional, explicitly authorized trust boundaries, not as a routine way to satisfy a difficult proof obligation.

Unverified operations must be narrowly scoped, rejected by default, bound to the reviewed code and authorization, and visible in verification results. Ordinary developers, dependencies and coding agents must not be able to approve their own exceptions. Surrounding type, ownership, information flow and authority protections must remain in force unless a specifically authorized trusted interface establishes an explicitly stated exception.

Distinguish properties established without such assumptions from properties that depend on trusted operations. A successful check with trusted assumptions is not evidence that those assumptions are true. Improve the precision and traceability of trusted assumptions as the verification architecture evolves.

The trusted authority for security-sensitive decisions must be separate from ordinary application code. Application authors may express intent and request permissions, but code must not gain the authority to approve those requests simply by compiling successfully.

## 8. Forge must practice security by construction

The compiler itself must follow the principles it enforces. Maintain explicit admission, resolution, verification and code-generation boundaries. Backends must accept only appropriately verified representations; security metadata and proof evidence must remain bound to the exact program compiled.

Every new operation must have defined semantics and security rules before it becomes executable. Verification and execution must agree on types, operators, control flow, ownership and observable behavior. Unsupported operations must fail closed.

Establish increasingly rigorous evidence through adversarial regression tests, independent reference semantics, differential execution, exhaustive finite-domain tests, generated programs, fuzzing and mutation testing. Test both acceptance of safe programs and rejection of unsafe programs. Tests are evidence of implementation behavior, not a substitute for soundness proofs.

Long-term objectives include machine-checked language semantics and soundness arguments, independently checkable proof certificates, verified compilation or independent translation validation, and verifiable artifact provenance. A verified representation, a successful solver response and a compiler written in a safe language are not by themselves proof of compiler correctness.

## 9. Permanent architecture: Forge, Shaper, Council and Inscription

The long-term toolchain is one integrated system with distinct construction and verification responsibilities. These names and boundaries are governing architectural decisions, not assertions about today's implementation.

| Name | Responsibility |
| --- | --- |
| **Forge** | The complete compiler and user-facing toolchain. Understands source semantics, resolves types and authority, establishes proof obligations, coordinates verification and compilation, and controls artifact publication. |
| **Shaper** | Forge's native compilation subsystem. Gives verified programs their machine-level form while preserving all required security properties. |
| **Council** | Forge's independent verification subsystem. Checks mathematical evidence and validates the actual native executable, including its confidentiality and other applicable security obligations. |
| **Inscription** | The independently checkable evidence format bound to the executable, recording established properties, derivations, applicable models and remaining trust assumptions. |

### 9.1 Native compilation ownership and target parity

Mairon must ultimately own its entire native compilation pipeline: intermediate representations, lowering, optimization, instruction selection, register allocation, stack and memory layout, instruction encoding, object generation, linking, executable generation and the necessary runtime infrastructure. Rust, LLVM, external linkers and other bootstrap components may remain temporarily trusted while the native pipeline matures; they must not become indispensable permanent compilation infrastructure. This does not require reinventing general-purpose proof-discovery engines.

The first instruction architecture is x86-64. Windows x64 (PE and Microsoft x64 ABI) and Linux x86-64 (ELF and System V AMD64 ABI) are first-class targets from the beginning. Native milestones must establish equivalent language semantics and required security guarantees on both platforms before being considered complete. They need not emit identical instructions or binaries. Share instruction semantics and common backend infrastructure while isolating platform-specific ABI, loader, runtime and executable-format requirements. Additional architectures must not require redesigning the language's security model.

### 9.2 Security-preserving representations and construction

Maintain distinct semantic and machine intermediate representations. The semantic IR expresses architecture-independent types, contracts, ownership, authority, effects and information flow. The machine IR represents low-level computation, control flow, registers, memory regions, storage lifetimes and security classifications, with target-specific lowering where needed. Security properties must be intrinsic to the representations and their validation, not optional metadata that a pass can discard. Bind verification evidence to the exact representation admitted for the next stage.

Logical value identity, state transitions and verification obligations must be independent of incidental physical storage decisions. A new logical value or version need not require a separate physical allocation or copy. Shaper must remain free to eliminate redundant storage, reuse locations and transform data movement wherever Council can independently establish preservation of the applicable semantics, ownership, confidentiality, lifetime and destruction obligations.

Shaper accepts only appropriately verified semantic representations. Its transformations must preserve required properties, including secret classification, resource ownership and destruction obligations. Optimization is permitted only when security and semantics are preserved. Target-specific instructions and operations must have defined semantics and applicable leakage rules before they are admitted.

### 9.3 Independent verification and the proof kernel

Council is independent of Shaper's construction decisions. It must not accept a generator's assertion that its own output is correct. Council independently decodes and validates the actual final executable, including relevant headers, linked instructions, data, ABI behavior, runtime calls and applicable security properties, against the verified semantics and formal models. Validation must cover all security-relevant executable behavior within the claimed scope; unsupported or inconclusive validation fails closed. Shaper cannot override Council. All applicable mandatory obligations must pass, not merely a majority.

Council also houses the small, auditable, solver-independent proof kernel. Mairon owns proof verification, not necessarily proof discovery. Z3 remains a valuable external engine for discovering mathematical proofs; replacing it with a general-purpose Mairon SMT solver is not a project objective. Built-in reasoning and other proof producers may supply evidence to the same kernel. Prefer established proof formats or sound adaptations where suitable, and independently check explicit derivations and their correspondence to the actual obligations. Do not trust a solver's bare success response as sufficient evidence in the mature architecture.

Progress toward machine-checked soundness of the proof kernel, correspondence between source semantics and generated obligations, and verified compilation or independent translation validation. A valid derivation of the wrong proposition is not a valid security proof. During bootstrap, accurately distinguish solver-trusted results, partial replay coverage and independently established results; do not label them as equivalent assurance. Ultimately, proof discovery may remain external without its mathematical correctness being part of the trusted computing base for independently checked obligations.

### 9.4 Inscription and artifact publication

Every Council-validated executable must carry an Inscription by default. It contains sufficient independently checkable evidence to substantiate the claimed guarantees, including semantic correspondence, mathematical proofs, applicable security and observation models, trusted assumptions, format version and cryptographic binding to the precise artifact. A signature, checksum or approval statement alone is not proof of correctness. Define a non-circular measurement scheme covering all security-relevant artifact contents and reject ambiguous, missing, unsupported or invalid evidence.

The intended interface is `forge build application.mai` followed by `forge verify application.exe` on Windows or `forge verify application` on Linux. Verification must treat the artifact and evidence as untrusted input, require no execution of the application, and ultimately require neither original source files nor Z3 when the embedded evidence is sufficient. The evidence should not require runtime processing or mapping into executable memory. Do not embed secret values merely to provide evidence.

A future `forge build application.mai --detached-inscription` option may package the same evidence in a detached `.inscription` file instead. Embedded evidence remains the default. The two forms must establish identical security guarantees; only packaging differs. No option may omit mandatory verification or evidence. The detached format must be cryptographically bound to its corresponding executable. Forge may discover the matching adjacent file or accept it explicitly; verification must not trust a filename alone.

Forge publishes a Council-validated artifact only after all applicable obligations have been independently established and the Inscription bound to the exact artifact. Missing or stripped evidence forfeits verified status. Artifact authenticity and publisher identity are separate from mathematical assurance. Temporary bootstrap artifacts must be identified honestly and must not be represented as fully Council-validated executables.

### 9.5 Development and naming boundaries

Forge remains the unified public interface; Shaper and Council are subsystems, and Inscription is an evidence format, not a separately required tool. Prefer simple English terminology with subtle mythical associations consistent with Mairon, Forge, Shaper, Council, Inscription, `shadow` and `Unseen`. New public names, keywords, types, commands and fundamental architectural decisions belong to the maintainer. Internal implementation details need not acquire separate branded names.

Develop the permanent architecture incrementally alongside the trusted bootstrap path. Prioritize components that survive self-hosting over disproportionate investment in temporary infrastructure. Preserve the independence of construction and verification even when both are implemented in Mairon.

## 10. Progressive reduction of the trusted computing base

Early development may explicitly trust established external components, including the Rust compiler and libraries, native linker, SDK, Z3, protected build environment, host operating system and hardware. These assumptions must be documented, and Mairon's own interfaces to those components must preserve the security properties it claims under those assumptions.

Prioritize the soundness, semantics, security mechanisms, standard library and usability of Mairon over prematurely replacing or independently verifying temporary bootstrap infrastructure. Avoid disproportionate hardening of components that the project intends to remove, provided their trust assumptions remain valid. This does not excuse a defect in Mairon's own enforcement or permit accepting attacker-controlled components as trusted.

Self-hosting is a major long-term milestone: Forge should ultimately be implementable in Mairon and build without Rust. Develop the Mairon-owned native infrastructure defined in Section 9 and eliminate external compiler and linker dependencies as the permanent pipeline matures. Minimize SDK and platform dependencies consistent with supported operating-system interfaces. Self-hosting alone does not establish compiler correctness, eliminate the initial bootstrap trust problem, or remove external dependencies that remain in use.

As maturity justifies the investment, progressively reduce remaining trust through independently checked proofs, verified or validated native compilation, reproducible and independently validated bootstrapping, and smaller trusted execution components. A verified host environment and hardware-level assurance may be explored later; they are not prerequisites for developing the language today.

## 11. Development for humans and autonomous coding agents

Mairon should enable ordinary developers and agents to concentrate on intended functionality. Secure standard-library interfaces, useful inference and verified abstractions should make ordinary code straightforward without requiring detailed knowledge of exploit classes or theorem proving.

Forge diagnostics must explain the violated or unestablished obligation, relevant types and authority, source location and counterexample when available. Diagnostics must be factual, actionable and machine-readable. They must distinguish established violations from limitations in verification capability and must never speculate about application intent, recommend weakening a guarantee or prescribe changes to intended application behavior.

Coding agents are subject to the same security rules as human authors. Their ability to edit application code must not imply the ability to weaken policy, approve `shadow`, modify trusted toolchains, forge evidence or publish unverified artifacts as verified. Deployment and build infrastructure must enforce these trust boundaries where needed.

Keep the authoring skill and examples aligned with actual compiler behavior. Never teach a planned feature as available or suggest a verification bypass as a routine repair.

### 11.1 Compiler responsiveness and incremental verification

Mairon should support fast, deterministic development workflows for humans and autonomous coding agents. Forge should avoid repeating unaffected analysis, proof discovery and compilation work across program changes. Compilation performance and time to actionable diagnostics are first-class engineering objectives alongside the performance of generated programs.

Incremental computation, reusable verification evidence, parallel analysis and persistent compiler infrastructure must preserve the same applicable guarantees as complete compilation. Cached results must never independently confer verification or security authority.

## 12. Native performance and practical expressiveness

Mairon aims to produce efficient native software on mainstream hardware without requiring security to be traded away for performance. Prove and erase redundant checks where their removal is justified; retain necessary runtime enforcement and defensive checks where assurance is incomplete.

Support practical systems programming, including persistent applications, resource management and interaction with the outside world. Prefer sound, composable abstractions over restrictions that unnecessarily exclude useful safe programs. When security and performance genuinely conflict, preserve the mandatory security property and improve the implementation rather than weakening the guarantee.

## 13. Limits and honest guarantees

Mairon is designed for authors who want secure software, not to make all harmful software impossible to write. A general-purpose compiler cannot infer the intended business policy or determine whether arbitrary data ought to be public from its contents alone. It cannot prove that a specification expresses a user's actual intent merely by proving that the implementation satisfies that specification.

Secure defaults, protected classifications, explicit authorization and reusable contracts should minimize accidental policy errors without requiring industry-specific security profiles. Application intent and legitimately granted authority still matter.

A compiler cannot universally guarantee availability against external failure, resistance to every physical or microarchitectural attack, correctness of unmodeled dependencies, or security on a compromised host. Security claims must identify their threat model, observer model, trusted components and enforcement boundaries. Never describe a source-level restriction as a machine-level guarantee without evidence.

The goal is to eliminate every class of accidental security vulnerability that a programming language and its toolchain can technically prevent, and to completely enforce every security guarantee Mairon establishes.

No preventable class of vulnerability shall be excluded from this objective merely because its prevention is difficult, computationally expensive, unconventional or beyond the capabilities of existing programming languages. Current implementation limitations are development challenges, not permanent boundaries of the language's security ambition.

The limits described in Section 13 acknowledge what lies fundamentally beyond Mairon's control. They must not be used to exclude security properties that Mairon could establish through future advances in its language semantics, verification mechanisms, compiler, standard library or runtime.

Every remaining trust assumption must be explicit, narrow and progressively reducible. Security claims must always reflect the guarantees actually established by the current implementation.

## 14. Governing development decisions

Evaluate proposed features by asking:

- Can an inexperienced programmer or coding agent accidentally misuse this feature to violate a security property?
- Can the insecure state or operation be made unrepresentable, statically rejected or subject to mandatory sound runtime enforcement?
- Can the implementation, dependency or caller bypass the protection, weaken its policy, or grant itself authority?
- Are the verification semantics and execution semantics consistent, including at trusted boundaries?
- Are the claimed guarantees backed by appropriate evidence, with limitations clearly documented?
- Does this work improve Mairon's own foundations, or does it prematurely optimize temporary trusted infrastructure?

### 14.1 Evaluation of proposed guarantees

Every proposed correctness or security guarantee must be evaluated according to the following decision process. The inability to establish a guarantee with current technology does not justify weakening it or abandoning research into its enforcement.

```mermaid
flowchart TD
    A["Proposed guarantee"] --> B{"Does the property depend on information fundamentally beyond Mairon's authority?"}

    B -->|Yes| C["Acknowledge the fundamental limitation"]
    B -->|No| L{"Are its semantics precisely defined?"}

    L -->|No| M["Develop the required semantics"]
    L -->|Yes| D{"Can the property be established statically?"}

    D -->|Yes| E{"Can Forge derive the required evidence automatically?"}
    D -->|No| F{"Can sound mandatory runtime enforcement be established?"}

    F -->|Yes| E
    F -->|No| G["Continue research or defer support"]

    E -->|No| H["Improve automatic reasoning"]
    E -->|Yes| I{"Can Council independently verify the required evidence?"}

    I -->|No| J["Improve verification mechanisms"]
    I -->|Yes| K["Implement and enforce the guarantee completely"]

    H --> G
    J --> G
    M --> G
```

A fundamental limitation lies beyond the information or authority available to the language. An implementation limitation reflects the current capabilities of the toolchain. The latter must never be misrepresented as the former.

Unsupported behavior must remain unavailable wherever its admission would compromise a mandatory guarantee. Development may proceed incrementally, but every supported subset must completely enforce its applicable guarantees.

Prefer a smaller sound language over a larger language with superficial guarantees. Do not preserve backward compatibility at the expense of security or architectural correctness during experimental development. Introduce features incrementally, document the actual supported subset in `SPEC.md`, and defer unsupported behavior rather than silently accepting it.

This document is maintained separately by the maintainer. Coding agents must treat it as read-only and must never modify it as part of ordinary development work. Conflicts with the vision must be reported and resolved in the implementation, not by editing this document.
