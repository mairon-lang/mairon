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

Bracket matching covers nested literals, reads and writes. Use `Array<T, N>` for an explicit element type and decimal count, including nested arrays and public copyable generic composites. `Array` and `length` remain ordinary identifiers outside array contexts. Run `forge check` to verify every index in paths such as `rows[i].cells[j]`, active alternatives and enclosing contracts. Use finite named refinements for numerical leaves of aggregate parameters. Array functions can return arrays. Use `forge build` on Windows x64 or Linux x86-64 and `forge verify` to check the executable.

Highlighting follows the draft Mairon syntax. Checking whether a value satisfies a refinement is a compiler responsibility.
