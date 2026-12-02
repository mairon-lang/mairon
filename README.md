# Mairon

Mairon is an experimental systems programming language designed to catch security errors at compile time. Its checker, Forge, can already verify integer ranges written into types.

## Try it

```mairon
type Port = u16 where self >= 1 && self <= 65535

fn https_port() -> Port {
    return 443
}
```

Install Rust, Cargo, and the Z3 command-line solver. Put `z3` on your PATH or set `MAIRON_Z3` to its absolute executable path. Then run the checker from the repository root:

```sh
cargo run --offline -- check examples/port.mai
```

Change `443` to `0` in the example and run it again. Forge points to the return value and explains which condition it violates.

## Project status

Forge uses Z3 to prove integer refinements and checks permissions on direct function calls. For example, a pure function cannot call one that declares network access. The roadmap includes resource ownership, native compilation, and a standard library. The [language specification](SPEC.md) describes the design.

For coding agents, copy the [Mairon skill folder](skills/mairon-lang/) from your Forge revision into your agent's skills directory.

## License

Choose either the [Apache 2.0](LICENSE-APACHE) or [MIT](LICENSE-MIT) license.
