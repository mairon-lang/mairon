# Mairon

Mairon is an experimental systems programming language designed to catch security errors before code runs. Its compiler, Forge, checks properties such as array bounds and resource ownership, as well as rules you declare, like conservation of funds.

> [!NOTE]
> Mairon is a research language and is not yet suitable for production use.

## Try it

Start with the heartbeat in the [security case studies](examples/README.md). It checks a claimed length against the bytes actually available before copying a reply.

Install Rust with Cargo and the Z3 command-line solver. Before compiling Forge, set `FORGE_TRUSTED_Z3` to the absolute path of a protected Z3 executable and `FORGE_TRUSTED_Z3_SHA256` to its independently verified SHA-256 digest. See the [toolchain setup](SPEC.md#toolchain-setup) for platform and installation requirements.

From the repository root, run:

```sh
cargo run --offline -- check examples/heartbeat/main.mai
```

## Learn more

- See what Forge supports today and where its guarantees apply. [Language specification](SPEC.md)
- Read about Mairon's long-term goals and design principles. [Language vision](VISION.md)
- Give a coding agent instructions for writing and checking Mairon programs. [Mairon authoring skill](skills/mairon-lang/)
- Add syntax highlighting for `.mai` files. [Visual Studio Marketplace](https://marketplace.visualstudio.com/items?itemName=mairon-lang.mairon-language) · [Open VSX](https://open-vsx.org/extension/mairon-lang/mairon-language)

## License

Choose either the [Apache 2.0](LICENSE-APACHE) or [MIT](LICENSE-MIT) license.
