# Mairon

Mairon is an experimental systems programming language designed to catch security errors before code runs. In today's prototype, you can put rules such as a valid port range in a type and have the Forge compiler enforce them.

> [!NOTE]
> Mairon is a research language and is not yet suitable for production use.

## Try it

Forge can infer finite numerical bounds across calls. The [calling domains example](examples/calling-domains.mai) combines ordinary arithmetic with a generic function and prints `10`.

The [generic readings example](examples/requirements.mai) selects the larger of two readings and prints `42`. Forge discovers that the values must support ordering by following the call from `peak` to `larger`.

```mairon
type Port = natural where itself >= 1 && itself <= 65535

function https_port() -> Port {
    return 443
}
```

Install Rust with Cargo and the Z3 command-line solver. Before compiling Forge, set `FORGE_TRUSTED_Z3` to the absolute path of a protected Z3 executable and `FORGE_TRUSTED_Z3_SHA256` to its independently verified SHA-256 digest. See the [toolchain setup](SPEC.md#toolchain-setup) for platform and installation requirements.

From the repository root, run:

```sh
cargo run --offline -- check examples/port.mai
```

In `examples/port.mai`, change `443` to `0` and run the command again. Forge rejects the return value because it falls outside the declared range.

The [conditional example](examples/conditional.mai) checks a conditional update and a shared return. The [processing example](examples/process.mai) moves a bounded amount between two counters. Forge infers their relationship from the updates.

## Learn more

- See what Forge supports today and where its guarantees apply. [Language specification](SPEC.md)
- Read about Mairon's long-term goals and design principles. [Language vision](VISION.md)
- Give a coding agent instructions for writing and checking Mairon programs. [Mairon authoring skill](skills/mairon-lang/)
- Add syntax highlighting for `.mai` files. [Visual Studio Marketplace](https://marketplace.visualstudio.com/items?itemName=mairon-lang.mairon-language) · [Open VSX](https://open-vsx.org/extension/mairon-lang/mairon-language)

## License

Choose either the [Apache 2.0](LICENSE-APACHE) or [MIT](LICENSE-MIT) license.
