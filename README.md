# Ochre

Ochre is a systems language for operating systems and other low-level work. Its syntax is
close to Rust's, with three big differences:

- **No borrow checker.** References are pointers that are never null and always aligned,
  with no lifetimes. Values are still moved, copied and dropped as in Rust.
- **Types are values.** A type is an ordinary value of type `type`, worked out while
  compiling, so functions can compute types. Compile-time code is ordinary code that runs
  inside the compiler.
- **Low-level control is built in.** Integers of any width (`u3`, `u24`), integer types
  narrowed by patterns (`u32 is 1..=10`), tagged unions of types (`IoError | u8`), raw
  pointers, `extern` functions, control over memory layout, and run-time type information
  for trait objects.

```ochre
fn main(): i32 {
    let answer = 6 * 7;
    answer
}
```

Ochre is an early, experimental project. The language changes often, and parts of the
standard library are unfinished. See [TODO.md](TODO.md) for what's planned and what's
known not to work.

## Building

You need a nightly Rust toolchain (picked automatically from `rust-toolchain.toml`) and,
to build executables, `clang`. Freestanding targets also need `lld`.

```sh
cd compiler
cargo build --release
cargo test
```

## Using the compiler

```sh
cargo run --release -- program.oc              # check the program
cargo run --release -- program.oc -o program   # build an executable
```

The compiler, `ochrec`, finds `core` and the other standard packages in `sysroot/`. Use
`--sysroot <dir>` or the `OCHRE_SYSROOT_PATH` environment variable to point it elsewhere.

`--target <triple>` compiles for another machine: the architecture can be `x86_64`,
`aarch64` or `riscv64`, and a target whose OS is `none` builds a freestanding program, as
for a kernel. The [language reference](docs/src/README.md#running-the-compiler) lists every
flag and shows a freestanding example.

## Repository layout

| Path | What it holds |
|---|---|
| [`compiler/`](compiler) | `ochrec`, the compiler, written in Rust. It emits LLVM IR and builds with `clang`. |
| [`sysroot/`](sysroot) | `core`, the standard package every program gets, written in Ochre. |
| [`docs/`](docs) | The language reference, an [mdBook](https://rust-lang.github.io/mdBook/). |
| [`editors/vscode/`](editors/vscode) | Syntax highlighting for VS Code. |

## Documentation

The language reference is online at <https://xvanc.github.io/ochre/>, and the compiler's
internals, as rustdoc, at <https://xvanc.github.io/ochre/rustdoc/>. Both are rebuilt on
every push to `main`.

The reference's source starts at [docs/src/README.md](docs/src/README.md). To read it
locally as a book, install mdBook and run:

```sh
mdbook serve docs
```

## Editor support

`editors/vscode` is a VS Code extension for `.oc` files. To install it, link it into your
extensions folder and restart VS Code:

```sh
ln -s "$PWD/editors/vscode" ~/.vscode/extensions/ochre-lang.ochre-0.1.0
```

## License

BSD 3-Clause. See [LICENSE](LICENSE).
