# Security Case Studies

These examples model documented software vulnerabilities and show how Forge, Mairon's compiler, rejects unsafe code at compile time. They are small models of failure classes, not exploit reproductions or claims about the security of the original applications.

Start with [heartbeat](heartbeat/main.mai). The program rejects malformed requests at runtime. Forge rejects source code at compile time when it cannot prove the required bounds.

---

## Heartbleed ([CVE-2014-0160](https://nvd.nist.gov/vuln/detail/CVE-2014-0160))

In April 2014, researchers disclosed a missing bounds check in OpenSSL's TLS heartbeat extension that allowed attackers to read up to 64 KiB of server memory per request.

* **Model:** [heartbeat/main.mai](heartbeat/main.mai) (Public native · prints `30`)
* **How Mairon prevents it:** `respond` validates `claimed <= payload.length` before copying bytes into a zero-padded `Echo` reply. Forge verifies every array index and proves the response length refinement holds.
* **Break it:** Remove `if claimed > payload.length { return Response.Rejected }`, or read `payload[i + 1]` inside the loop. Forge rejects both edits because the bounds can no longer be proved.

## TrueType Directory Parsing ([CVE-2025-27363](https://nvd.nist.gov/vuln/detail/CVE-2025-27363) and [CVE-2010-2807](https://nvd.nist.gov/vuln/detail/CVE-2010-2807))

Font rendering engines like FreeType have repeatedly suffered out-of-bounds reads and integer overflows when parsing crafted `sfnt` table offsets and lengths.

* **Model:** [truetype/main.mai](truetype/main.mai) & [truetype/decoding.mai](truetype/decoding.mai) (Public native · prints `68`)
* **How Mairon prevents it:** Big-endian offsets and lengths are decoded without wrapping, checked against the 48-byte buffer, and wrapped in a `Table` bundle carrying `where itself.offset + itself.length <= 48`. Downstream reads rely on that type invariant.
* **Break it:** Delete the `where` clause on `Table`, or remove a length check before constructing `Table`. Forge rejects `last_byte` or the `Table` constructor.

## Batch Token Overflow ([CVE-2018-10299](https://nvd.nist.gov/vuln/detail/CVE-2018-10299))

In April 2018, an integer overflow in an Ethereum ERC-20 `batchTransfer` function allowed attackers to multiply a recipient count by an amount to wrap the total to zero and mint arbitrary tokens.

* **Model:** [batch-transfer/main.mai](batch-transfer/main.mai) (Public native · prints `500`)
* **How Mairon prevents it:** Forge widens `count * amount` to prevent wrap-around. The program rejects totals above `1000` before settlement. Council, Mairon's independent verifier, checks that the `where itself.available + itself.distributed == 1000` invariant holds on every loop iteration.
* **Break it:** Insert `set ledger.available to 999` right before the `while` loop. Each field still fits its individual range, but Forge rejects the broken conservation invariant.

## PDF Operand Stack ([CVE-2016-0117](https://nvd.nist.gov/vuln/detail/CVE-2016-0117) and [Microsoft](https://learn.microsoft.com/en-us/security-updates/securitybulletins/2016/ms16-028))

In March 2016, Microsoft patched a critical Windows PDF parsing flaw where malformed PostScript-style stack operations could corrupt memory or trigger out-of-bounds stack access.

* **Model:** [pdf-calculator/main.mai](pdf-calculator/main.mai) (Public native · prints `-3`)
* **How Mairon prevents it:** `push` and `apply` check stack capacity and minimum depth before indexing `cells`, verify the active `Instruction` variant before reading its operand, and check for zero divisors under Euclidean division.
* **Break it:** Remove `if depth >= 2` in `push`, or remove `if depth < 2` in `apply`. Forge rejects the out-of-bounds write or index subtraction.

## Secret Leakage ([CVE-2025-31479](https://nvd.nist.gov/vuln/detail/CVE-2025-31479) and [GitHub](https://github.com/advisories/GHSA-26wh-cc3r-w6pj))

Sensitive credentials frequently leak into logs, crash dumps, or error paths when treated like ordinary strings or booleans.

* **Models:** [protected-credential/comparison.mai](protected-credential/comparison.mai) (Source only) & [protected-credential/hosted.mai](protected-credential/hosted.mai) (Hosted native · prints `0`)
* **How Mairon prevents it:** Comparing an `Unseen<Word>` produces `Unseen<bool>`, preventing branches or public returns from inspecting the result. In the hosted entry, `mairon-host` acquires the credential into locked, dump-excluded memory, erases the comparison, and wipes the page before returning.
* **Break it:** Change `matches` in `comparison.mai` to return `bool`, or change `65535` to `65534` in `hosted.mai`'s `Word` refinement. Forge rejects secret disclosure and incomplete acquisition domains.

The hosted example requires explicit host authorization. Direct execution exits with status `1`. Run it with `cargo test --offline --test port security_examples_hosted_credential`. Memory protection depends on the host and OS. See [Secret Protection](../SPEC.md#6-secret-protection-unseent).

## File Descriptor Exhaustion ([CVE-2018-1114](https://nvd.nist.gov/vuln/detail/CVE-2018-1114))

In 2018, a file-handling flaw in Undertow leaked open file descriptors on error paths, allowing attackers to exhaust server handles.

* **Models:** [file-lifecycle/main.mai](file-lifecycle/main.mai) & [file-lifecycle/file.mai](file-lifecycle/file.mai) (Source only)
* **How Mairon prevents it:** Capabilities (`! {Disk}`) and scoped `FileRead` permits restrict file access, while linear ownership ensures every successfully acquired `FileHandle` is closed exactly once via `Disk.close`.
* **Break it:** Omit the `release(owned)` call, use `owned` twice, or remove `! {Disk}` from `probe`.

---

## Running & Verifying

Once Forge is built (see [Toolchain setup](../SPEC.md#toolchain-setup)), check any case study from the repository root:

```sh
cargo run --offline -- check examples/heartbeat/main.mai
```

Stop after `check` for **source-only** examples. Keep sibling modules together.

For **public native** cases (`heartbeat`, `truetype`, `batch-transfer`, `pdf-calculator`), compile an executable and verify its embedded Inscription:

```sh
cargo run --offline -- build examples/heartbeat/main.mai -o demo.exe
cargo run --offline -- verify demo.exe
cargo run --offline -- verify demo.exe --source examples/heartbeat/main.mai
```

Verification checks the executable and its embedded evidence without running it. `--source` also checks that the executable corresponds to the supplied project. See the [compilation pipeline](../SPEC.md#8-compilation-pipeline) for trust assumptions.

On Windows x64, run `.\demo.exe`. On Linux x86-64, replace `demo.exe` with `demo` in all three commands and run `./demo`. To experiment, edit the input literals in `main` and rebuild with a fresh output path.

Run the full regression suite—including hosted credential tests and rejected edits—with:

```sh
cargo test --offline --test port security_examples
```

## Current Proof Limits

* **TrueType:** Council uses `Table`'s `where` clause to verify `last_byte`, but cannot yet prove `offset + length <= 48` from a single dynamic guard. `read` splits the five aligned offsets so each length check has a fixed upper bound.
* **Heartbeat & PDF Calculator:** Forge cannot yet infer bounds for `while i < claimed` or carry a mutable stack bundle across loop iterations, so the examples use a fixed traversal with `break` and explicit `depths` tracking.
* **Signed Division:** Council currently requires separate `right > 0` and `right < 0` guards rather than a single `right != 0` check for signed division in `pdf-calculator`.

An unavailable proof is not evidence that a particular input would fail at runtime.