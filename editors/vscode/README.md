# Mairon for Visual Studio Code

Open a `.mai` file to highlight Mairon source. The grammar recognizes refinement types, capability names, linear resources, generic declaration parameters, type applications and secret types such as `Unseen<T>`. The extension also provides comment toggling and bracket matching.

```mairon
type Port = natural where itself >= 1 && itself <= 65535

function main() -> natural {
    start port: Port at 443
    if port == 443 {
        set port to 8443
    }
    return port
}
```

The existing bracket matching also covers array literals, reads and writes. In source-only array modules, use `Array<T, N>` for an explicit element type and decimal count. `Array` and `length` remain ordinary identifiers outside their array contexts. Use `forge check` to validate element contracts and zero-based public whole-number indices. Bounds may follow from refinements, conditional guards or inferred loop invariants. Array parameters require Boolean or finite named numerical elements. Use `start a at [1, 2]`, `bind old to a` and `set a[0] to 3` to update a local while preserving a snapshot. Array programs cannot be built.

Highlighting follows the draft Mairon syntax. Checking whether a value satisfies a refinement is a compiler responsibility.
