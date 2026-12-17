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

Highlighting follows the draft Mairon syntax. Checking whether a value satisfies a refinement is a compiler responsibility.
