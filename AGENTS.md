# Agent instructions for Forge

## Governing language vision

**Read `VISION.md` before planning or implementing changes.** It defines Mairon's long-term direction and mandatory design principles. Read `SPEC.md` for precise language semantics, the current supported subset and documented implementation boundaries. Use both documents when making architectural decisions; a planned capability in the vision is not evidence that it is implemented.

- Preserve the universal security model. Do not introduce security profiles, ordinary verification bypasses, unchecked fallbacks, or flags that weaken mandatory protections.
- Reject unsupported or unproven behavior, unless mandatory sound runtime enforcement establishes the required property. Prefer secure-by-construction representations and APIs over warnings or author discipline.
- Treat application code, dependencies and coding agents as untrusted with respect to security authority. Do not grant authority through effect declarations, allow self-approval of `shadow`, or weaken established policies to resolve verification failures.
- Prioritize soundness and the verified compiler pipeline over feature count. Define security semantics before executable support, preserve admission and verification boundaries, and add positive, negative and interaction regression tests for changes to security-sensitive behavior.
- Respect the explicitly documented trusted computing base. During bootstrap, prioritize Mairon's own security architecture over replacing or exhaustively hardening trusted external toolchains and hosts. Do not silently expand trust assumptions or claim independent verification where it does not exist.
- **Never modify `VISION.md`.** Treat it as read-only. This includes edits, additions, deletions, renames, formatting changes and automated rewrites. The maintainer updates the vision separately, outside ordinary agent work. If a proposed change conflicts with the vision, report the conflict and propose a sound alternative. Do not edit the vision or weaken the security model.

## Compiler architecture and verification boundaries

`src/main.rs` dispatches CLI commands and renders diagnostics. `src/lexer.rs` retains source offsets. `src/parser.rs` constructs the syntax tree. `src/check.rs` checks supported programs and produces counterexamples.

Resolve types and declaration identities in `src/check/typed.rs` before symbolic or ownership verification. Keep native lowering behind the checker-issued native program in `src/check/native.rs`. When adding an operation, define its verification rules and resolved representation before adding a backend case. Native code generation uses declaration identities selected by verification for local reads, guards and calls.

`src/solver.rs` translates proof obligations to SMT-LIB and handles solver responses. Accept an obligation only when the solver establishes that a counterexample is impossible.

## Platform and architecture parity

Windows and Linux are equally supported, first-class platforms. No supported platform is secondary.

- Implement new features, security mechanisms, bug fixes and architectural changes across all applicable supported platforms within the same development milestone.
- A feature is not complete until its functionality, semantics and security guarantees have been validated across all applicable supported platforms and processor architectures.
- Share compiler, backend, verification and runtime infrastructure wherever technically possible. Isolate platform-specific and processor-specific behavior behind clearly defined interfaces.
- Do not duplicate common security logic in platform-specific implementations when it can be implemented and maintained centrally.
- Platform-specific and processor-specific implementations must follow the same language semantics, security principles and mandatory verification requirements.
- Never weaken a security guarantee to accommodate a particular operating system or processor architecture.
- Differences in instruction sets, executable formats, calling conventions and operating-system interfaces must remain implementation details rather than differences in language behavior.
- Run the relevant regression and security tests on every affected supported target. Do not claim platform parity when execution or verification remains untested.

These requirements apply equally to future supported operating systems and processor architectures. Introducing a new target must not require duplicating the language's fundamental semantics or security architecture.

Prefer shared infrastructure over short-term platform-specific solutions, even when establishing the shared architecture requires additional initial development effort.

## Backward compatibility during language development

Mairon is experimental. Breaking changes to the language and Forge CLI are welcome when they improve safety, correctness, or clarity. Replace superseded behavior directly and update affected code, tests, examples, and documentation in the same change. Do not add compatibility shims or deprecation periods; **prioritize a clean codebase.**

Keep this policy until the maintainers explicitly adopt a stability policy. The earliest point to reconsider is after Mairon can compile its own compiler and building it no longer requires Rust.

## Naming and comment conventions

Name files, modules, types, functions, internal interfaces, tests and test artifacts according to their enduring semantic or architectural responsibilities.

Test names and failure messages must describe the behavior, invariant, verification property or regression condition being tested.

Use architectural or language-feature prefixes when they clarify what a test exercises. Prefer existing module context over redundant prefixes. Integration tests may name the responsible component, subsystem or language feature. Choose prefixes for their enduring technical meaning.

Development milestone identifiers, review finding identifiers and temporary implementation phases must not determine permanent naming or appear as substitutes for technical descriptions in source code, tests or current technical documentation.

Identifiers with actual semantic, architectural or protocol meaning are unaffected by this policy.

Follow the established repository comment style. Use concise comments to explain non-obvious semantics, security invariants, mathematical assumptions and implementation decisions. Avoid decorative separator banners, temporary milestone numbering, and comments that merely repeat what the surrounding code already expresses.

## Development workflow and testing

Work from the directory containing `Cargo.toml`. Build with `cargo build --offline`, run the suite with `cargo test --offline`, and lint with `cargo clippy --offline --all-targets -- -D warnings`. Run `cargo fmt --check` to check formatting.

The checker and its integration tests use a local Z3 executable. Configure it as described in the README.

Exercise user-visible behavior through the CLI in `tests/port.rs`. Unsupported code must produce a failing exit status from `forge check`.

## Documentation responsibilities

Keep each principal documentation file focused on its intended audience and purpose:

| File | Purpose |
| --- | --- |
| `README.md` | The public GitHub landing page and concise introduction for first-time readers. Explain why Mairon matters, show a small runnable example, provide essential getting-started steps, and link to deeper documentation. Do not duplicate the specification, detailed implementation notes, exhaustive feature inventories or test procedures. |
| `SPEC.md` | The authoritative technical description of Mairon as it exists today: supported syntax, semantics, verification guarantees, implementation boundaries and current limitations. Clearly distinguish supported behavior from anything not yet implemented. |
| `VISION.md` | The long-term destination and governing design principles: what Mairon is intended to become. Maintainer-owned and strictly read-only for coding agents. Not a progress tracker or implementation specification. |
| `AGENTS.md` | Instructions for agents working on the repository: development workflow, architectural constraints, testing requirements and documentation responsibilities. Not a language tutorial or a duplicate of the specification. |
| `CONTRIBUTING.md` | Guidelines for human contributors. Intended strictly for human contributors; coding agents should ignore this file; do not treat it as agent instructions or duplicate `AGENTS.md` rules here. |
| `skills/mairon-lang/SKILL.md` | Practical authoring instructions for agents writing Mairon programs: supported syntax, safe idioms, runnable examples and CLI usage. Teach only actual supported behavior; move extensive reference material into linked `references/` files. |

Place new information in the document that owns it. Link to authoritative details rather than repeating them. Keep the README short, approachable and focused on the value of the language; do not turn it into a changelog, technical specification or internal development report. Update documentation only when its own purpose requires a change, and never modify `VISION.md`.

### Keep the authoring skill current

**Always update `skills/mairon-lang/SKILL.md` and every affected file under `skills/mairon-lang/references/` (such as `skills/mairon-lang/references/grammar.md`) in the same change whenever their guidance needs to change. Keep `SKILL.md`, including frontmatter and examples, within 5,000 tokens.** Keep essential instructions in the entry point and move deeper material into linked files under `references/` as it grows.

Before finishing a change to syntax, grammar, types, verification guarantees, diagnostics, CLI commands, or standard-library availability, audit and compare the actual compiler behavior against `SKILL.md` AND every file under `skills/mairon-lang/references/` (as well as `SPEC.md`, examples, and editor docs). Update all affected references, examples, and tests in the same change so no stale syntax or semantics remain in `references/`. Internal refactors with identical user-visible behavior need no documentation churn.

Use `VISION.md` for long-term design intent and `SPEC.md` for language semantics and implementation status. Teach a feature as available only after Forge implements it. Keep runnable examples in the skill's fenced `mairon` blocks so the CLI integration test checks them. Keep proposed syntax and deliberately failing examples outside those blocks.

### Keep the README useful to readers

Update the root `README.md` only when its public introduction, essential setup commands, example or high-level claims would otherwise become misleading. Write for someone encountering Mairon for the first time. Use plain language, keep the example runnable, and distinguish implemented features from ambitions. Link to `SPEC.md` for current technical details, `VISION.md` for long-term goals and the authoring skill for practical agent guidance. Routine implementation changes, new regression tests and detailed verification rules belong elsewhere, not in the README.

## Completion reporting

In completion reports, distinguish implemented guarantees, runtime enforcement, trusted assumptions, planned work and tests actually executed. Never claim formal soundness or successful tests without evidence.
