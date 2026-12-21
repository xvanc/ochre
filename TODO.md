# TODO

## Language

- **Implied bounds.** Allow bounds on a struct's or enum's `<..>` parameters, as in
  `struct Box<T, A: Allocator = Global>`. Check them wherever the type is completed, so
  `Box<u8, u32>` is an error where it's written and the default is checked too. Assume
  them in every impl and function that mentions the type, so they're never repeated.
  - Until then, struct and enum parameters can't have bounds. Each `Drop` impl must cover
    every instance of its type (`check_drop_impl` in `compiler/src/eval/mod.rs`). Generic bodies
    are checked for each instance, so `drop` can use `A`'s methods without a bound.
  - Once types can have bounds, relax the `Drop` rule so a `Drop` impl may repeat them.
- **`dyn A + B`** (stage 5).
- **`uptr` (and `iptr`)**, if needed: an integer that holds a whole pointer, separate from
  `usize`. It's the same width as `usize` except where pointers carry more than an address,
  as on CHERI (C's `uintptr_t` vs `ptraddr_t`). Make it a distinct type, not an alias for
  `u64` or `u32`, so code that mixes it with a fixed width fails on every target rather
  than only on some.
- **Building in place**: the one part of allocation the language has to do. The
  intrinsics are done: `@ptr_write`, `@ptr_read`, `@drop_in_place`, `@sizeof_val`,
  `@alignof_val`, `@memcpy`, `@memmove` and `@memset`.
- **Step 7** of the union and enum plan.
- **`for` over `Iterator`.** `for` only takes ranges, arrays and `&[N]T`/`&[]T` today.
- **Attributes.** `repr(packed)` is parsed but ignored (see Freestanding).

## Library

- **`TryFrom` between integers** in `core.convert`. The `uN`/`iN` impls can match widths
  with `@unsigned_int(N)` and `@signed_int(N)`. `usize` and `isize` need their own impls,
  checked against the target's width.
- **An `alloc` package** in the sysroot, with `Box` and `Vec`, and a `std` package over it.
  Each container stores its allocator as a field of
  type `A = Global`. `Global` is a zero-sized type that calls a global hook, so the default
  costs nothing, and `Box<T, &Arena>` works for arenas.

## Targets

- **Target specs.** `--target <triple>` picks `X86_64`, `AARCH64` or `RISCV64` by the
  triple's architecture (`Target::from_triple` in `compiler/src/tcx/mod.rs`), and the IR gets its
  `target triple`. Without it, the target is the host's. Still to do: spec files, and a
  spec giving:
  - the LLVM datalayout (left to LLVM's default for the triple today);
  - pointer and `usize` widths, kept separate (see Known limits);
  - the `_BitInt` chunk size and other C ABI details, now fixed for each architecture;
  - features such as soft-float or no SIMD, for kernels;
  - the default code model and relocation model, now passed with `--clang-arg`;
  - linker and link arguments.

  Expose what code needs as constants in `core`, such as `core.arch.POINTER_WIDTH`, so
  code can branch on the target while compiling. The evaluator's `Memory` is made with
  `X86_64`'s pointer size before the target is set (`TyCtxt::new`); it should follow the
  spec. A 32-bit target (RV32) is the first that would need this.
- **Freestanding.** Done: a triple with OS `none` builds with no C runtime or libc and no
  C `main` (linked with `lld`), `-c` builds an object file, `--clang-arg` passes linker
  scripts and assembly files, and the compiler gives weak `memcpy`, `memmove` and
  `memset`. `#[link_section]`, `#[align]` and `#[no_mangle]` place, align and export
  functions and statics, and `#[align]` aligns types. The `boots_on_riscv64` test boots a
  kernel under QEMU. Still to do:
  - `#[repr(packed)]` (parsed but ignored): loads and stores take their alignment from
    the field's type, so a packed field needs the alignment of the place it's in followed
    through codegen;
  - static libraries as outputs;
  - faster `mem*` functions than byte by byte;
  - `__udivti3`, `__fixunsdfti` and the like, which LLVM calls for `u128` division and
    float conversions (and soft-float arithmetic, without `F`/`D`), from compiler-rt or
    Ochre code;
  - atomics (`amo*`, `lr`/`sc`), for more than one hart;
  - inline assembly, which isn't started. Until then, assembly goes in `.S` files.
- **Loadable modules**, such as kernel modules and plugins. They use the target's native
  object format, not one of our own: ELF `ET_REL` for kernels (like Linux's `.ko`: the
  loader applies relocations and resolves symbols against an export table, with no PLT or
  GOT), and `ET_DYN` (position-independent) for user-space `dlopen`. The target spec picks
  which. Everything done while compiling happens when the module is built, against the
  host's interface as a source package. Needs:
  - **Stable symbol names.** Ochre functions are `ochre:{instance name}` with a suffix from
    `unique_name` that depends on the order code was generated in. Mangle from the package,
    path and generic arguments so a name comes out the same in every build.
  - **An interface hash** in a section such as `.ochre.interface`: the compiler version,
    the target, and the layouts and signatures of what the module uses from the host. The
    loader refuses a module that doesn't match, like Linux's `vermagic`. That makes Ochre's
    own ABI safe across the boundary: structs, enums, and `dyn Trait` (`fn init(): &dyn
    Driver`). Type identity already works across binaries: `@downcast` and `@same_type`
    compare a type's hash, not only its descriptor's address.
  - **Exports**: a way to mark what the host makes available to modules, such as
    `#[export]`, and to emit the table the loader resolves against. `#[no_mangle]` gives a
    plain symbol, but no table.
  - **Globals defined once.** A module compiles its own copies of generic functions, which
    is fine for code. But a global in a generic or in a shared package must be defined in
    the host and imported by the module, not duplicated.
  - Object output without linking, from Freestanding.

## Packages

Dependencies are source, as in Zig, and each package names its own with `@import`: no
manifest, no flags but `--sysroot`, and no library format. See `compiler/src/package.rs` and
`docs/src/modules.md`.

- **Stacked preludes.** Only `core.prelude` is in scope everywhere. Once there are `alloc`
  and `std` packages, a program that imports one might want its prelude (`Box`, `Vec`)
  without a `use`: decide how, or whether, one gets in scope.
- **Two copies of one package** in different directories are two packages, with
  incompatible types. Fetching and versions stay outside the compiler: a tool that fills
  in directories `@import` paths point to, or vendoring.
- **A build cache**, later: the MIR and object code of non-generic code, keyed by the
  package's contents, the target and the flags.
- Code meant for something other than Ochre ships through the C ABI: a `.a` or `.so` plus
  `extern` declarations, built with Freestanding's library outputs.
- `@import` in a package that only the sysroot has, such as `std` on a freestanding
  target: `std`'s parts that need an OS should `@compile_error` where they're used.

## Known limits

- Branches of an `if` or `match` must have the same type, even where a union is wanted:
  `fn g(c: bool): A | B { if c { A } else { B } }` is an error. Use `return` in a branch,
  or a `let a: A | B = A;` first.
- `as` can't convert a value into a union: `5 as u8 as (u8 | bool)` is an error.
- A pattern that matches a whole union member only accepts a lone name. For a member like
  `[2]u8`, use a `const` alias.
- Narrowing with `as` through a reference only works for a single member.
- Assigning through a raw pointer drops the old value. Use `@ptr_write` for memory that was
  never set.
- `#[repr(C)]` is the only repr. There's no `repr(align)`.
- Inside the compiler, `usize` still takes the target's pointer width: `IntWidth::Ptr`
  (`compiler/src/hir/mod.rs`) and `Target::ptr_bits` (`compiler/src/tcx/mod.rs`), and codegen uses
  `ptr_bits()` for slice lengths and vtable sizes. A target where they differ, like CHERI,
  needs a separate size width in `Target`.
