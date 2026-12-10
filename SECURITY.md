# Security Policy

Security is a core design goal of Mairon and the Forge compiler. We appreciate responsible disclosure of any security vulnerabilities, soundness bugs, or capability bypasses.

## Supported Versions

Mairon is currently in active, experimental prototype development. Security fixes are applied directly to the `main` branch.

| Version | Supported          |
| ------- | ------------------ |
| `main`  | :white_check_mark: |

## Reporting a Vulnerability

**Please do not report security vulnerabilities through public GitHub issues.**

Instead, please report them privately using GitHub's built-in **Private Vulnerability Reporting** feature:

1. Navigate to the **[Security](https://github.com/mairon-lang/mairon/security)** tab of this repository.
2. Click **"Report a vulnerability"** to open a private advisory draft.

### What to Include

To help us reproduce and verify the issue quickly, please include:

* A clear description of the vulnerability and its potential impact.
* A minimal reproducible `.mai` example (or Rust test case) demonstrating the issue.
* For compiler/verifier bugs: the expected behavior vs. actual behavior, along with your Z3 and Rust toolchain versions.

## Scope & Areas of Interest

We are particularly interested in reports involving:

* **Type System & Verification Soundness:** Programs that bypass refinement type checks or cause the Forge compiler to accept invalid proofs.
* **Capability Escapes:** Unauthorized access to resources outside declared capabilities.
* **Host Runtime Safety:** Memory safety issues, panics, or undefined behavior in `runtime/host` or generated code.
* **Toolchain Integrity:** Flaws in Z3 solver invocation, hash verification (`FORGE_TRUSTED_Z3_SHA256`), or build isolation.

## Response Process

* **Acknowledgment:** We aim to acknowledge receipt of your report within **3–5 business days**.
* **Updates:** We will keep you informed as we investigate, develop a fix, and prepare a patch.
* **Disclosure:** Once a fix is merged, we will coordinate public disclosure and credit you in the security advisory (unless you prefer to remain anonymous).
