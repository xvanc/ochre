# The Ochre language reference

Ochre is a systems language for operating-system and other low-level work. Its syntax is
close to Rust's, with three big differences:

- **No borrow checker.** References are pointers that are never null and always aligned,
  with no lifetimes. Values are still moved, copied and dropped as in Rust.
- **Types are values.** A type is an ordinary value of type `type`, worked out while
  compiling. Besides generic structs, functions can compute types. Compile-time code is
  ordinary code that runs inside the compiler.
- **Low-level control is built in.** The language has integers of any width (`u3`,
  `u24`), integer types narrowed by patterns (`u32 is 1..=10`), tagged unions of types
  (`IoError | u8`), raw pointers, `extern` functions, and control over memory layout.

This reference describes the language as the compiler, `ochrec`, implements it today. Each
page covers one topic.

| Page | What it covers |
|---|---|
| [Basics](basics.md) | Source files, comments, names, literals, `let`, blocks, operators, casts |
| [Types](types.md) | Integers, floats, `bool`, `char`, `str`, tuples, arrays, slices, references, raw pointers, function types, `type`, `module` |
| [Control flow](control-flow.md) | `if`, `match`, `is`, loops, labels, `break` with a value, `return`, `defer`, `?` |
| [Patterns](patterns.md) | Every kind of pattern, exhaustiveness, matching through references, `as` |
| [Structs and enums](structs-and-enums.md) | Definitions, literals, `.Name`, discriminants, generic structs and enums, defaults |
| [Unions](unions.md) | `A \| B` types: making them, matching them, widening errors with `?` |
| [Pattern types](pattern-types.md) | `T is P`: a type narrowed to the values a pattern matches |
| [Functions](functions.md) | Parameters, `self`, generics, `const` parameters, `where`, function pointers, `const fn`, `extern` |
| [Traits](traits.md) | Traits, impls, methods, associated constants and types, trait fields, operators, `Deref`, `dyn`, run-time type information |
| [Compile-time code](compile-time.md) | Types as values, `const`, `const { }` blocks, functions that make types, what can run while compiling |
| [Modules and packages](modules.md) | `mod`, files, `use`, visibility, generic modules, `core` and the prelude, `@import` |
| [Memory](memory.md) | Moves, `Copy`, `Drop`, drop order, references and raw pointers, pointer arithmetic, statics, layout, allocation |
| [Builtins and attributes](builtins.md) | Every `@builtin` and every attribute |

## Running the compiler

```sh
ochrec program.oc              # check the program and print its globals and type layouts
ochrec program.oc -o program   # build an executable (needs clang)
```

Other flags:

- `--types` prints each function's locals with their types.
- `--hir` prints the program with every name's resolution.
- `--mir` prints each function's MIR.
- `--emit-llvm` prints the LLVM IR.
- `--sysroot <dir>` takes `core` and the other packages `@import("name")` finds from
  `dir`. The `OCHRE_SYSROOT_PATH` environment variable does the same.
- `--target <triple>` compiles for another machine, such as `riscv64-unknown-none-elf`.
  The architecture can be `x86_64`, `aarch64` or `riscv64`.
- `-c` with `-o` builds an object file rather than an executable.
- `--clang-arg <arg>` passes `arg` to `clang` when building, as
  `--clang-arg=-mcmodel=medany`, or a `.S` or `.c` file to build and link in. Give it once
  for each argument.

A program starts at `fn main`, which returns `()` or an integer. The integer becomes the
exit code.

```ochre
fn main(): i32 {
    let answer = 6 * 7;
    answer
}
```

### Freestanding programs

A target whose OS is `none` (or that has none, as `riscv64-unknown-elf`) is freestanding,
as for a kernel. There's no C runtime or libc, and no C `main`: `fn main` is an ordinary
function. The program starts where its startup code (usually assembly) jumps to,
typically an `extern "C"` function. Those are always built and exported under their own
names. The executable is linked with `lld`. LLVM calls `memcpy`, `memmove` and `memset`
for copies and fills, so the compiler gives simple byte-by-byte versions of them, weak so
that one linked in from elsewhere wins.

```sh
ochrec kernel.oc --target riscv64-unknown-none-elf -o kernel.elf \
    --clang-arg=-mcmodel=medany --clang-arg=-T --clang-arg=kernel.ld --clang-arg=start.S
```

```ochre
extern "C" fn kmain(): ! {
    let uart = 0x10000000 as *mut u8;
    for b in "hello\n".as_bytes() { @volatile_write(uart, *b); }
    loop {}
}
```

Without `-march` and `-mabi`, `riscv64` is `clang`'s default for the triple: `rv64imac`,
with the soft-float `lp64` ABI. Pass `--clang-arg=-march=rv64gc --clang-arg=-mabi=lp64d`
for hardware floats. Every object linked together must use the same ABI.
