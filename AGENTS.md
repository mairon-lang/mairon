# Contributing to Forge

Work from the directory containing `Cargo.toml`. Build with `cargo build --offline`, run the suite with `cargo test --offline`, and lint with `cargo clippy --offline --all-targets -- -D warnings`. Run `cargo fmt --check` to check formatting.

`src/main.rs` dispatches CLI commands and renders diagnostics. `src/lexer.rs` retains source offsets. `src/parser.rs` constructs the syntax tree. `src/check.rs` checks supported programs and produces counterexamples. Exercise user-visible behavior through the CLI in `tests/port.rs`. Unsupported code must produce a failing exit status from `forge check`.

## Keep the authoring skill current

The checker and its integration tests use a local Z3 executable. Configure it as described in the README. `src/solver.rs` translates proof obligations to SMT-LIB and handles solver responses. Accept an obligation only when the solver establishes that a counterexample is impossible.

**Always update `skills/mairon-lang/SKILL.md` in the same change whenever its guidance needs to change.** Before finishing a change to syntax, types, verification guarantees, diagnostics, CLI commands, or standard-library availability, compare the actual compiler behavior with the skill and its linked references. Update affected examples and tests as part of that change. Internal refactors with identical user-visible behavior need no documentation churn.

Use `SPEC.md` for design intent. Teach a feature as available only after Forge implements it. Keep runnable examples in the skill's fenced `mairon` blocks so the CLI integration test checks them. Keep proposed syntax and deliberately failing examples outside those blocks.

## Keep the README useful to readers

Update the root `README.md` in the same change whenever the project overview, supported features, setup commands, example, or roadmap would otherwise be misleading. Write for someone trying Mairon for the first time. Use plain language, keep the example runnable, and distinguish implemented features from plans. Link to the spec or authoring skill for details. Internal changes need a README edit only if they affect what readers need to know.
