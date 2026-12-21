use std::path::Path;

use crate::{
    diagnostics::{Diag, DiagCtxt},
    hir,
    package::Loader,
    source_map::SourceMap,
    tcx::TyCtxt,
};

/// Compiles `src`, which must parse and resolve cleanly, and returns the summary of what
/// was evaluated along with the diagnostics.
fn check(src: &str) -> (String, Vec<Diag>) {
    let src = src.to_string();
    crate::with_big_stack(move || check_inner(&src, Output::Values))
}

/// Each diagnostic's message for `src`, then its notes', indented.
fn errors_with_notes(src: &str) -> Vec<String> {
    let mut out = vec![];
    for diag in check(src).1 {
        out.push(diag.msg);
        out.extend(diag.children.into_iter().map(|c| format!("  {}", c.msg)));
    }
    out
}

/// Like [`check`], but returns what `--types` prints: each type-checked function's locals.
pub(crate) fn check_types(src: &str) -> (String, Vec<Diag>) {
    let src = src.to_string();
    crate::with_big_stack(move || check_inner(&src, Output::Types))
}

/// Like [`check`], but returns what `--mir` prints: each function's MIR.
pub(crate) fn check_mir(src: &str) -> (String, Vec<Diag>) {
    let src = src.to_string();
    crate::with_big_stack(move || check_inner(&src, Output::Mir))
}

/// Which summary [`check_inner`] gives.
enum Output {
    Values,
    Types,
    Mir,
}

fn check_inner(src: &str, output: Output) -> (String, Vec<Diag>) {
    let dcx = DiagCtxt::new();
    let mut source_map = SourceMap::new();
    // `src` is the main package's root file; `core` comes from disk.
    let mut read = |path: &Path| match path.to_str() {
        Some("test.oc") => Ok(src.to_string()),
        _ => crate::package::read_file(path),
    };
    let mut loader = Loader::new(&mut source_map, &dcx, &mut read);
    let program = loader
        .load_program(Path::new("test.oc"), &crate::default_sysroot_path())
        .unwrap();
    assert!(
        !dcx.has_errors(),
        "{src:?} failed to parse: {:#?}",
        dcx.take()
    );
    let hir = hir::lower(&program.root, &program.deps(), &program.imports, &dcx);
    assert!(
        !dcx.has_errors(),
        "{src:?} failed to lower: {:#?}",
        dcx.take()
    );
    let mut tcx = TyCtxt::new(&hir, &dcx);
    tcx.step_limit = 2_000_000;
    let summary = tcx.check_file();
    let summary = match output {
        Output::Values => summary,
        Output::Types => tcx.types_summary(),
        Output::Mir => tcx.mir_summary(),
    };
    (summary, dcx.take())
}

/// The summary of `src`, which must compile without errors.
fn summary(src: &str) -> String {
    let (summary, diags) = check(src);
    assert!(diags.is_empty(), "unexpected diagnostics: {diags:#?}");
    summary
}

/// The message of each diagnostic for `src`.
fn errors(src: &str) -> Vec<String> {
    check(src).1.into_iter().map(|d| d.msg).collect()
}

#[test]
fn globals_and_arithmetic() {
    assert_eq!(
        summary(
            "const A = 2 + 3 * 4;\nconst B: u8 = A - 4;\nconst C = 0xff + 0b1_0000;\nconst D = B << 2;\nconst M: i8 = -128;"
        ),
        "\
const A: {integer} = 14
const B: u8 = 10
const C: {integer} = 271
const D: u8 = 40
const M: i8 = -128
"
    );
}

#[test]
fn integer_overflow_and_range() {
    assert_eq!(
        errors("const X: u8 = 255 + 1;\nconst Y: u8 = (255 as u8) + 1;"),
        // Untyped, `255 + 1` is worked out exactly, and only `256` has to fit.
        [
            "literal out of range for `u8`",
            "attempt to compute `255 + 1`, which would overflow"
        ]
    );
    assert_eq!(
        errors("const X: u3 = 8;"),
        ["literal out of range for `u3`"]
    );
    assert_eq!(
        errors("const X: i8 = -129;"),
        ["literal out of range for `i8`"]
    );
    assert_eq!(
        errors("const X = 1 / 0;"),
        ["attempt to divide `1` by zero"]
    );
    assert_eq!(
        errors("const X: u8 = 1;\nconst Y = -X;"),
        ["cannot apply unary operator `-` to type `u8`"]
    );
    assert_eq!(
        errors("const X: u8 = 1;\nconst Y: u16 = 2;\nconst Z = X + Y;"),
        ["mismatched types"]
    );
}

#[test]
fn arbitrary_width_integers() {
    assert_eq!(
        summary(
            "const A: u3 = 7;\nconst B: i5 = -16;\nconst S1 = @sizeof(u1);\nconst S24 = @sizeof(u24);\n\
             const S48 = @sizeof(u48);\nconst A128 = @alignof(u128);\nconst W = 7 as u3 + 0;"
        ),
        "\
const A: u3 = 7
const B: i5 = -16
const S1: usize = 1
const S24: usize = 4
const S48: usize = 8
const A128: usize = 16
const W: u3 = 7
"
    );
    // Casts truncate to the width.
    assert_eq!(
        summary("const T = 13 as u3;\nconst N = 255 as i4;"),
        "const T: u3 = 5\nconst N: i4 = -1\n"
    );
}

#[test]
fn wide_integers() {
    // The evaluator is exact at any width. Storage follows C's `_BitInt`: past 64 bits,
    // 8-byte chunks aligned to 8, except that 128 bits is `__int128`.
    assert_eq!(
        summary(
            "const M: u128 = 0xffff_ffff_ffff_ffff_ffff_ffff_ffff_ffff;\n\
             const P: u256 = (1 as u256) << 200;\nconst S65 = @sizeof(u65);\nconst S129 = @sizeof(u129);\n\
             const S256 = @sizeof(u256);\nconst A256 = @alignof(u256);\nconst A128 = @alignof(i128);\n\
             const W: u130 = !(0 as u130);\nconst X: i65535 = -3;"
        ),
        "\
const M: u128 = 340282366920938463463374607431768211455
const P: u256 = 1606938044258990275541962092341162602522202993782792835301376
const S65: usize = 16
const S129: usize = 24
const S256: usize = 32
const A256: usize = 8
const A128: usize = 16
const W: u130 = 1361129467683753853853498429727072845823
const X: i65535 = -3
"
    );
    assert_eq!(
        errors("const A: u130 = (0 as u130) - 1;"),
        ["attempt to compute `0 - 1`, which would overflow"]
    );
    assert_eq!(
        errors("const A: u200 = (1 as u200) << 200;"),
        ["attempt to shift left by `200`, which would overflow"]
    );
}

#[test]
fn struct_and_enum_layouts() {
    assert_eq!(
        summary("struct S { a: u8, b: u32, c: u16 }\nstruct Node { next: *mut Node, val: u32 }"),
        "\
struct S: size 8, align 4
    a: u8 at 6
    b: u32 at 0
    c: u16 at 4
struct Node: size 16, align 8
    next: *mut Node at 0
    val: u32 at 8
"
    );
    // `#[repr(C)]` keeps declaration order, padding and all.
    assert_eq!(
        summary("#[repr(C)]\nstruct S { a: u8, b: u32, c: u16 }"),
        "\
struct S: size 12, align 4
    a: u8 at 0
    b: u32 at 4
    c: u16 at 8
"
    );
    assert_eq!(
        summary(
            "enum Color { Red, Green = 5, Blue }\nenum Opt { None, Some(u32) }\nenum Big: u16 { A }"
        ),
        "\
enum Color: size 1, align 1, repr u8
    Red = 0
    Green = 5
    Blue = 6
enum Opt: size 8, align 4, repr u8
    None = 0
    Some = 1
enum Big: size 2, align 2, repr u16
    A = 0
"
    );
    assert_eq!(
        errors("enum E { A = 1, B = 1 }"),
        ["discriminant value `1` assigned more than once"]
    );
    assert_eq!(
        errors("struct S { s: str }"),
        ["the size for values of type `str` cannot be known at compilation time"]
    );
}

#[test]
fn recursive_types() {
    assert_eq!(
        errors("struct A { b: B }\nstruct B { a: A }"),
        ["recursive type `A` has infinite size"]
    );
}

#[test]
fn cycles() {
    assert_eq!(
        errors("const X = Y;\nconst Y = X;"),
        ["cycle detected when evaluating `X`"]
    );
    assert_eq!(
        errors("const X = f();\nfn f(): u8 { X }"),
        ["cycle detected when evaluating `X`"]
    );
}

#[test]
fn generic_types_are_identified_by_their_arguments() {
    assert_eq!(
        summary(
            "fn Vec(const T: type): type { struct { data: *mut T, len: usize } }\n\
             const SAME = Vec(u8) == Vec(u8);\nconst DIFF = Vec(u8) == Vec(u16);\n\
             const SIZE = @sizeof(Vec(u8));\nconst NAME = @typename(Vec(u8));"
        ),
        "\
const SAME: bool = true
const DIFF: bool = false
const SIZE: usize = 16
const NAME: &str = \"Vec(u8)\"
"
    );
}

#[test]
fn union_types() {
    // One form for each set of members: flattened, without repeats or `!`, sorted.
    assert_eq!(
        summary(
            "struct Big { a: u64, b: u64 }\n\
             fn never(x: u8 | !): u8 { x }\n\
             fn Either(a: type, b: type): type { a | b }\n\
             const A = u8 | bool;\nconst B: type = (bool | u8) | u8;\nconst SAME = A == B;\n\
             const NEVER = @typename(@typeof(never(1)));\n\
             const BUILT = Either(u16, Either(bool, u32));\n\
             const SIZE = @sizeof(A);\nconst BIG = @sizeof(Big | u16);\nconst ALIGN = @alignof(Big | u16);\n\
             const PTR = @typename(*(u8 | bool) | (u8 is 1..) | (fn(): u8));"
        ),
        "\
struct Big: size 16, align 8
    a: u64 at 0
    b: u64 at 8
const A: type = bool | u8
const B: type = bool | u8
const SAME: bool = true
const NEVER: &str = \"u8\"
const BUILT: type = bool | u16 | u32
const SIZE: usize = 2
const BIG: usize = 24
const ALIGN: usize = 8
const PTR: &str = \"*(bool | u8) | (fn(): u8) | (u8 is 1..)\"
"
    );
    assert_eq!(
        errors_with_notes("const A = str | u8;\nfn f(_x: u8 | []u8) {}"),
        [
            "`str` can't be a member of a union",
            "  a union holds the value of whichever member it is, so each member needs a size",
            "  use a pointer to it, like `&str`",
            "`[]u8` can't be a member of a union",
            "  a union holds the value of whichever member it is, so each member needs a size",
            "  use a pointer to it, like `&[]u8`",
        ]
    );
}

#[test]
fn values_into_unions() {
    assert_eq!(
        summary(
            "fn widen(x: u8 | bool): u8 | bool | u32 { x }\n\
             const A: u8 | bool = 5;\nconst B: u8 | bool = true;\n\
             const C = widen(B);\nconst D = widen(A);\nconst F: f32 | bool = 1.5;\n\
             const SAME = @typename(@typeof(C)) == \"bool | u32 | u8\";"
        ),
        "const A: bool | u8 = 5\nconst B: bool | u8 = true\nconst C: bool | u32 | u8 = true\n\
         const D: bool | u32 | u8 = 5\nconst F: bool | f32 = 1.5\nconst SAME: bool = true\n"
    );
    assert_eq!(
        errors_with_notes(
            "const G: u8 | u16 = 1;\nconst H: bool | char = 1;\n\
             fn f(x: u8 | u16 | bool): u8 | bool { x }"
        ),
        [
            "can't tell which member of `u16 | u8` this is",
            "  convert it to one, like `1 as u16`",
            "mismatched types",
            "  a `bool | char` is made from a value of one of its members, `bool`, `char`, or a union of some of them",
            "mismatched types",
            "  a `bool | u8` is made from a value of one of its members, `bool`, `u8`, or a union of some of them",
        ]
    );
}

#[test]
fn matching_unions_while_compiling() {
    assert_eq!(
        summary(
            "enum IoError { Timeout, BadSector(u32) }\nenum ParseError { Eof, Bad(u8) }\n\
             fn code(e: IoError | ParseError | u8): u32 {\n\
                 match e {\n\
                     .Timeout => 1,\n\
                     .BadSector(n) if n > 10 => 100 + n,\n\
                     IoError => 50,\n\
                     ParseError | u8 as rest => narrow(rest),\n\
                 }\n\
             }\n\
             fn narrow(x: ParseError | u8): u32 { if x is u8 as n { n as u32 } else { 7 } }\n\
             fn kind(t: type): u32 { match t { u8 => 1, bool => 2, IoError => 3, _ => 0 } }\n\
             const A = code(IoError.BadSector(20));\nconst B = code(IoError.BadSector(2));\n\
             const C = code(ParseError.Eof);\nconst D = code(9);\n\
             const K = kind(IoError) * 100 + kind(bool) * 10 + kind(u16);"
        )
        .lines()
        .filter(|l| l.starts_with("const"))
        .collect::<Vec<_>>(),
        [
            "const A: u32 = 120",
            "const B: u32 = 50",
            "const C: u32 = 7",
            "const D: u32 = 9",
            "const K: u32 = 320"
        ]
    );
}

#[test]
fn compile_time_functions_are_specialised_and_checked() {
    // Every argument is known in the body, not just the `const` ones.
    assert_eq!(
        summary(
            "fn Pair(a: type, b: type): type { (a, b) }\n\
             fn Arr(t: type, n: usize): type { [n]t }\n\
             fn First((a, _): (type, type)): type { a }\n\
             const P = Pair(u8, u16);\nconst A = Arr(u32, 3);\nconst F = First((u16, u32));"
        ),
        "const P: type = (u8, u16)\nconst A: type = [3]u32\nconst F: type = u16\n"
    );
    // Only the branch taken is checked where that's known, so recursion can end.
    assert_eq!(
        summary(
            "fn Nested(const n: usize): type { if n == 0 { u8 } else { [2]Nested(n - 1) } }\n\
             const S = @sizeof(Nested(3));"
        ),
        "const S: usize = 8\n"
    );
    // The body is checked before it runs: a mistake on a path it doesn't take is found.
    assert_eq!(
        errors(
            "fn Bad(n: usize): type {\n    let mut i: usize = 0;\n    while i < n { i += 1; }\n    \
             if i == 100 { let _x: u8 = true; u8 } else { u16 }\n}\nconst T = Bad(2);"
        ),
        ["mismatched types"]
    );
}

#[test]
fn only_the_branch_taken_is_checked_when_known() {
    // In any function: a condition made of constants picks the one branch that's checked,
    // as Zig does, so code for other targets and other instances can be there.
    let src = "enum Arch { X86, Arm }\nimpl Copy for Arch {}\nconst ARCH = Arch.Arm;\n\
               mod x86 { pub fn setup(): u32 { 1 } }\n\
               fn target(): u32 { if ARCH == .X86 { x86.setup(true) } else { 2 } }\n\
               fn below<const N: usize>(): usize {\n    \
               if N > 0 { let a: [N - 1]u8 = .{ 0; N - 1 }; a.len() } else { 0 }\n}\n\
               fn pow2(n: usize): bool { n != 0 && n & (n - 1) == 0 }\n\
               fn fast<const N: usize>(): u32 { if const { pow2(N) } { 1 } else { 0 } }\n";
    assert_eq!(
        summary(&format!(
            "{src}const T = target();\nconst B0 = below.<0>();\nconst B3 = below.<3>();\n\
             const F = fast.<8>() * 10 + fast.<6>();"
        )),
        "\
enum Arch: size 1, align 1, repr u8
    X86 = 0
    Arm = 1
const ARCH: Arch = Arch.Arm
const T: u32 = 2
const B0: usize = 0
const B3: usize = 2
const F: u32 = 10
"
    );
    // Not when working the condition out would run code meant for run time: a call of an
    // ordinary function, or a mutable global. Then both branches are checked.
    assert_eq!(
        errors(
            "fn pow2(n: usize): bool { n != 0 && n & (n - 1) == 0 }\n\
             fn a(): u32 { if pow2(4) { 1 } else { let _y: u8 = \"no\"; 0 } }\n\
             static mut COUNTER: u32 = 0;\n\
             fn b(): u32 { if COUNTER > 0 { let _z: u8 = 'c'; 1 } else { 0 } }"
        ),
        ["mismatched types", "mismatched types"]
    );
}

#[test]
fn comparisons_only_read_their_operands() {
    // Neither a global nor a local whose type isn't `Copy` is moved out of by `==` or `<`,
    // so the local can still be used afterwards.
    let (summary, diags) = check(
        "enum Arch { X86, Arm }\nconst ARCH = Arch.Arm;\n\
         fn is_x86(): bool { ARCH == .X86 }\n\
         fn same(): bool { let a = Arch.Arm; let b = Arch.Arm; let s = a == b && ARCH != a; let _c = a; s }\n\
         const X = is_x86();\nconst S = same();",
    );
    assert!(diags.is_empty(), "{diags:?}");
    assert_eq!(
        summary,
        "\
enum Arch: size 1, align 1, repr u8
    X86 = 0
    Arm = 1
const ARCH: Arch = Arch.Arm
const X: bool = false
const S: bool = false
",
    );
}

#[test]
fn opaque_types_of_locals_only_known_as_the_code_runs() {
    // A type a local only holds as the code runs can still be used as one: checked knowing
    // nothing about it, and made the type it holds as the code runs, here `u8` or `u16`,
    // for the generic functions too.
    let src = "fn from<T>(n: usize): T { n as T }\n\
               fn back<T>(x: T): usize { x as usize }\n\
               fn twice<T>(x: T): T { x + x }\n\
               fn first<T>(xs: [2]T): T { xs[0] }\n\
               fn Num(n: usize): type {\n    \
               let mut t = u8;\n    if n > 100 { t = u16; }\n    let T = t;\n    \
               let x: T = from.<T>(n);\n    let y = twice(from.<T>(n));\n    \
               let s: [2]T = .{ y, x };\n    let z: T = first(s);\n    \
               if back(z) == 2 * n { [2]T } else { bool }\n}\n\
               const A = Num(10);\nconst B = Num(200);";
    let (summary, diags) = check(src);
    assert!(diags.is_empty(), "{diags:?}");
    assert_eq!(summary, "const A: type = [2]u8\nconst B: type = [2]u16\n");

    // A `mut` local, and an expression using one, used once each: their values where
    // they're used.
    let src = "fn from<T>(n: usize): T { n as T }\n\
               fn back<T>(x: T): usize { x as usize }\n\
               fn size<T>(_x: &T): usize { @sizeof(T) }\n\
               fn fill<T>(n: u8): T { .{ n; @sizeof(T) } }\n\
               fn Once(n: usize): type {\n    \
               let mut t = u8;\n    while n > 255 * @sizeof(t) { t = u32; }\n    \
               let k = back(from.<t>(n));\n    let mut m: usize = @sizeof(t);\n    \
               let a = fill.<[m]u8>(7);\n    m = 0;\n    let s = size(&a);\n    \
               if k == n && s == @sizeof(t) { [s]u8 } else { bool }\n}\n\
               const A = Once(9);\nconst B = Once(1000);";
    let (summary, diags) = check(src);
    assert!(diags.is_empty(), "{diags:?}");
    assert_eq!(summary, "const A: type = [1]u8\nconst B: type = [4]u8\n");
}

#[test]
fn opaque_types_know_nothing() {
    // Each use of a `mut` local is a type of its own; nothing is known of one, so it has no
    // fields and implements no traits.
    let src = "fn from<T>(n: usize): T { n as T }\n\
               fn copies<T: Copy>(x: T): T { x }\n\
               struct P { a: u8 }\n\
               fn Two(n: usize): type { let mut t = u8; if n > 1 { t = u16; } let _a: t = from.<t>(1); t }\n\
               fn Field(n: usize): type { let mut t = P; let T = t; let p: T = from.<T>(n); let _b = p.a; T }\n\
               fn Bound(n: usize): type { let mut t = u8; let T = t; let _c = copies(from.<T>(n)); T }\n\
               const A = Two(1);\nconst B = Field(1);\nconst C = Bound(1);";
    assert_eq!(
        errors(src),
        [
            "mismatched types",
            "no field `a` on type `T`",
            "the trait bound `T: core.marker.Copy` is not satisfied"
        ]
    );
}

#[test]
fn types_built_as_compile_time_code_runs() {
    // Types worked out by loops, in variables that change, and from them, structs, arrays,
    // pointers, generic enums, and what `@sizeof` says.
    let src = "fn Deep(n: usize): type {\n    let mut t = u8;\n    let mut i: usize = 0;\n    \
               while i < n { t = [2]t; i += 1; }\n    t\n}\n\
               fn Rep(t: type, n: usize): type {\n    let mut total: usize = 0;\n    let mut i: usize = 0;\n    \
               while i < n { total += 2; i += 1; }\n    [total]t\n}\n\
               fn Boxed(n: usize): type { let t = Deep(n); struct { inner: *t, size: usize } }\n\
               fn Bytes(n: usize): type { let t = Deep(n); [@sizeof(t)]u8 }\n\
               fn Opt(n: usize): type { let t = Deep(n); Option.<t> }\n";
    assert_eq!(
        summary(&format!(
            "{src}const D = Deep(3);\nconst R = Rep(u8, 3);\nconst B = @sizeof(Boxed(2));\n\
             const S = Bytes(4);\nconst O = @sizeof(Opt(1));"
        )),
        "\
const D: type = [2][2][2]u8
const R: type = [6]u8
const B: usize = 16
const S: type = [16]u8
const O: usize = 3
"
    );
}

#[test]
fn where_clauses() {
    let src = "fn Buf(const N: usize): type where N > 0 { [N]u8 }";
    assert_eq!(
        summary(&format!("{src}\nconst B = Buf(4);")),
        "const B: type = [4]u8\n"
    );
    let (_, diags) = check(&format!("{src}\nconst B = Buf(0);"));
    assert_eq!(diags[0].msg, "`where` clause not satisfied");
    // Found by type-checking the call, as the global's initializer is checked.
    assert!(
        diags[0]
            .spans
            .iter()
            .any(|s| s.label.as_deref() == Some("this is `false`"))
    );

    let src = "trait Dev {}\nstruct Disk {}\nimpl Dev for Disk {}\n\
               fn Driver(const T: type): type where T: Dev { struct { dev: T } }";
    summary(&format!("{src}\nconst D = Driver(Disk);"));
    assert_eq!(
        errors(&format!("{src}\nconst D = Driver(u8);")),
        ["the trait bound `u8: Dev` is not satisfied"]
    );
}

#[test]
fn functions_loops_and_control_flow() {
    assert_eq!(
        summary(
            "fn fib(n: u64): u64 { if n < 2 { n } else { fib(n - 1) + fib(n - 2) } }\n\
             fn sum(n: u32): u32 { let mut s: u32 = 0; for i in 0..n { s += i; } s }\n\
             fn first_square_over(n: u32): u32 { let mut i: u32 = 0; loop { if i * i > n { break i; } i += 1; } }\n\
             fn early(x: u8): u8 { if x > 3 { return 3; } x }\n\
             fn find(n: u32): u32 { 'outer: for i in 1..10 { for j in 1..10 { if i * j == n { break 'outer i; } } } else { 0 } }\n\
             const F = fib(20);\nconst S = sum(10);\nconst Q = first_square_over(50);\nconst E = early(9);\nconst N = find(42);"
        ),
        "\
const F: u64 = 6765
const S: u32 = 45
const Q: u32 = 8
const E: u8 = 3
const N: u32 = 6
"
    );
}

#[test]
fn enums_and_matching() {
    let src = "\
enum Shape { Circle(u32), Rect { w: u32, h: u32 }, Empty }
fn area(s: Shape): u32 {
    match s {
        .Circle(r) => 3 * r * r,
        .Rect { w, h } => w * h,
        .Empty => 0,
    }
}
fn classify(n: u8): u32 { match n { 0 => 0, 1..=9 => 1, 10 | 20 => 2, _ => 3 } }
const A = area(.Rect { w: 4, h: 5 });
const C = area(Shape.Circle(2));
const E = area(.Empty);
const K = classify(5) + classify(20) * 10 + classify(99) * 100;
const IS = .Circle(1) is .Circle(_);";
    // `IS` has no type to infer `.Circle` from.
    let (_, diags) = check(src);
    assert_eq!(diags.len(), 1, "{diags:#?}");
    assert_eq!(diags[0].msg, "can't tell what `.Circle` is a member of");

    let src = src.replace("const IS = .Circle(1)", "const IS = Shape.Circle(1)");
    let out = summary(&src);
    assert!(out.contains("const A: u32 = 20\nconst C: u32 = 12\nconst E: u32 = 0\nconst K: u32 = 321\nconst IS: bool = true\n"), "{out}");
}

#[test]
fn methods_and_associated_items() {
    assert_eq!(
        summary(
            "struct Point { x: i32, y: i32 }\n\
             impl Point {\n\
                 const ORIGIN: Point = Point { x: 0, y: 0 };\n\
                 fn new(x: i32, y: i32): Self { Point { x, y } }\n\
                 fn dot(self: &Self, other: Point): i32 { self.x * other.x + self.y * other.y }\n\
             }\n\
             const D = Point.new(1, 2).dot(Point.new(3, 4));\nconst O = Point.ORIGIN;"
        ),
        "\
struct Point: size 8, align 4
    x: i32 at 0
    y: i32 at 4
const D: i32 = 11
const O: Point = Point { x: 0, y: 0 }
"
    );
    assert_eq!(
        errors("struct P { x: u8 }\nconst A = P { x: 1 }.y;"),
        ["no field `y` on type `P`"]
    );
}

#[test]
fn struct_literal_errors() {
    let (_, diags) = check("struct P { count: u8 }\nconst Q = P { cuont: 1 };");
    assert_eq!(diags[0].msg, "struct `P` has no field named `cuont`");
    assert_eq!(
        diags[0].children[0].msg,
        "a field with a similar name exists: `count`"
    );
    assert_eq!(
        errors("struct P { x: u8, y: u8, z: u8 }\nconst Q = P { y: 1 };"),
        ["missing fields `x` and `z` in initializer of `P`"]
    );
    assert_eq!(
        errors("struct P { x: bool }\nconst Q = P { x: 1 };"),
        ["mismatched types"]
    );
}

#[test]
fn arrays() {
    assert_eq!(
        summary(
            "const T: [4]u8 = .{ 1, 2, 3, 4 };\nconst Z = [3]u16 { 0; 3 };\nconst L = T.len();\nconst E = T[2];\n\
             fn total(a: [3]u32): u32 { let mut s: u32 = 0; for x in a { s += x; } s }\n\
             const S = total(.{ 1, 2, 3 });"
        ),
        "\
const T: [4]u8 = .{ 1, 2, 3, 4 }
const Z: [3]u16 = .{ 0, 0, 0 }
const L: usize = 4
const E: u8 = 3
const S: u32 = 6
"
    );
    assert_eq!(
        errors("const T: [2]u8 = .{ 1, 2, 3 };"),
        ["mismatched types"]
    );
    assert_eq!(
        errors("const T = [2]u8 { 1, 2 };\nconst X = T[5];"),
        ["index out of bounds: the length is 2 but the index is 5"]
    );
}

#[test]
fn assignment_needs_mut() {
    assert_eq!(
        errors("fn f(): u8 { let x = 1; x = 2; x }\nconst X = f();"),
        ["cannot assign twice to immutable variable `x`"]
    );
    // A `let` without a value can be given one later.
    assert_eq!(
        summary("fn f(): u8 { let x: u8; x = 2; x }\nconst X = f();"),
        "const X: u8 = 2\n"
    );
    assert_eq!(
        summary(
            "struct P { x: u8 }\nfn f(): P { let mut p = P { x: 1 }; p.x = 5; p }\nconst X = f();"
        ),
        "struct P: size 1, align 1\n    x: u8 at 0\nconst X: P = P { x: 5 }\n"
    );
    assert_eq!(
        errors("static mut G: u8 = 0;\nconst { G = 1; }"),
        ["can't modify static `G` while compiling"]
    );
}

#[test]
fn pointers() {
    assert_eq!(
        summary(
            "struct P { x: i32, y: i32 }\n\
             impl P {\n\
                 fn bump(self: &mut Self) { self.x += 1; }\n\
                 fn sum(self: &Self): i32 { self.x + self.y }\n\
             }\n\
             fn swap(a: &mut u32, b: &mut u32) { let t = *a; *a = *b; *b = t; }\n\
             fn swapped(): [2]u32 { let mut x: u32 = 1; let mut y: u32 = 2; swap(&mut x, &mut y); .{ x, y } }\n\
             fn bumped(): i32 { let mut p = P { x: 1, y: 10 }; p.bump(); p.bump(); p.sum() }\n\
             fn raw(): u8 { let mut a: [4]u8 = .{ 1, 2, 3, 4 }; let p = &mut a[2] as *mut u8; p->* = 9; a[2] }\n\
             fn low(): u8 { let x: u32 = 0x11223344; let p = &x as *u32 as *u8; p->* }\n\
             fn field(): i32 { let mut p = P { x: 3, y: 4 }; let r = &mut p.y; *r = 40; p.y }\n\
             fn slice(): usize { let a: [3]u16 = .{ 1, 2, 3 }; let s: &[]u16 = &a; s.len() + s[2] as usize }\n\
             const SWAPPED = swapped();\nconst BUMPED = bumped();\nconst RAW = raw();\nconst LOW = low();\n\
             const FIELD = field();\nconst SLICE = slice();"
        ),
        "\
struct P: size 8, align 4
    x: i32 at 0
    y: i32 at 4
const SWAPPED: [2]u32 = .{ 2, 1 }
const BUMPED: i32 = 13
const RAW: u8 = 9
const LOW: u8 = 68
const FIELD: i32 = 40
const SLICE: usize = 6
"
    );
    // Globals: pointers into other globals, into memory kept for the global, and to
    // addresses that only exist at run time.
    assert_eq!(
        summary(
            "static TABLE: [3]u32 = .{ 10, 20, 30 };\nconst SECOND: &u32 = &TABLE[1];\nconst READ = *SECOND;\n\
             const KEPT: &u8 = &7;\nconst SEVEN = *KEPT;\nconst VGA = 0xb8000 as *mut u16;\nconst S: &str = \"hi\";"
        ),
        "\
static TABLE: [3]u32 = .{ 10, 20, 30 }
const SECOND: &u32 = (&TABLE + 4)
const READ: u32 = 20
const KEPT: &u8 = &<data of KEPT>
const SEVEN: u8 = 7
const VGA: *mut u16 = 0xb8000 as *mut u16
const S: &str = \"hi\"
"
    );
}

#[test]
fn len_through_references() {
    // `len` is a method, so it's found through references like any other: on the
    // reference itself for a slice or `str`, which is where their length is.
    assert_eq!(
        summary(
            "static A: [3]u8 = .{ 1, 2, 3 };\nconst R = (&A).len();\nconst RR = (&&A).len();\n\
             const SL: &[]u8 = &A;\nconst N = SL.len();\nconst NN = (&SL).len();\nconst H = \"hello\".len();"
        ),
        "\
static A: [3]u8 = .{ 1, 2, 3 }
const R: usize = 3
const RR: usize = 3
const SL: &[]u8 = &A[..3]
const N: usize = 3
const NN: usize = 3
const H: usize = 5
"
    );
    assert_eq!(
        errors("const A: [3]u8 = .{ 1, 2, 3 };\nconst N = A.len(1);"),
        ["this method takes 0 arguments but 1 argument was supplied"]
    );
}

#[test]
fn pointer_arithmetic() {
    assert_eq!(
        summary(
            "fn sum(p: *u32, n: usize): u32 { let mut s: u32 = 0; for i in 0..n { s += p.add(i)->*; } s }\n\
             fn walk(): u32 { let a: [4]u32 = .{ 1, 2, 3, 4 }; sum(&a as *[4]u32 as *u32, 4) }\n\
             fn back(): u16 { let a: [3]u16 = .{ 7, 8, 9 }; let end = (&a[2] as *u16).add(1); end.sub(3)->* }\n\
             fn dist(): isize { let a: [5]u64 = .{ 0; 5 }; let p = &a[4] as *u64; let q = &a[1] as *u64; p.offset_from(q) }\n\
             fn bytes(): u8 { let x: u32 = 0x11223344; (&x as *u32 as *u8).byte_add(3)->* }\n\
             fn neg(): u8 { let a: [2]u8 = .{ 5, 6 }; let p = &a[1] as *u8; p.offset(-1)->* }\n\
             const WALK = walk();\nconst BACK = back();\nconst DIST = dist();\nconst BYTES = bytes();\nconst NEG = neg();\n\
             const MMIO = (0xfee0_0000 as *mut u32).add(0x20 / 4);"
        ),
        "\
const WALK: u32 = 10
const BACK: u16 = 7
const DIST: isize = 3
const BYTES: u8 = 17
const NEG: u8 = 5
const MMIO: *mut u32 = 0xfee00020 as *mut u32
"
    );
    assert_eq!(
        errors(
            "fn past(): u8 { let a: [2]u8 = .{ 1, 2 }; let p = &a[0] as *u8; p.add(3)->* }\n\
             fn apart(): isize { let a: u8 = 1; let b: u8 = 2; (&a as *u8).offset_from(&b as *u8) }\n\
             fn at_end(): u8 { let a: [2]u8 = .{ 1, 2 }; (&a[0] as *u8).add(2)->* }\n\
             const A = past();\nconst B = apart();\nconst C = at_end();"
        ),
        [
            "pointer arithmetic left `a`",
            "can't measure the distance between pointers into different variables",
            "out-of-bounds pointer use",
        ]
    );
}

#[test]
fn self_parameters() {
    assert_eq!(
        summary(
            "struct P { x: i32 }\n\
             impl P {\n\
                 fn get(&self): i32 { self.x }\n\
                 fn bump(&mut self) { self.x += 1; }\n\
                 fn take(self): i32 { self.x * 10 }\n\
                 fn take_mut(mut self): i32 { self.x += 5; self.x }\n\
             }\n\
             const A = { let mut p = P { x: 1 }; p.bump(); p.get() };\n\
             const B = P { x: 3 }.take();\nconst C = P { x: 3 }.take_mut();"
        ),
        "struct P: size 4, align 4\n    x: i32 at 0\nconst A: i32 = 2\nconst B: i32 = 30\nconst C: i32 = 8\n"
    );
}

#[test]
fn generic_impls() {
    // An impl with parameters applies to every type its own type matches, with the
    // parameters bound to the parts they stand for, and its `where` clause met.
    assert_eq!(
        summary(
            "trait Sum { fn total(&self): i32; }\n\
             impl<const N: usize> Sum for [N]i32 {\n\
                 fn total(&self): i32 { let mut s: i32 = 0; let mut i: usize = 0; while i < N { s += self[i]; i += 1; } s }\n\
             }\n\
             trait Name { fn name(&self): &str; }\n\
             impl<T> Name for *T where @sizeof(T) == 1 { fn name(&self): &str { \"byte pointer\" } }\n\
             const D = { let a: [4]i32 = .{ 1, 2, 3, 4 }; a.total() };\n\
             const E = @implements([2]i32, Sum);\nconst F = @implements([2]u8, Sum);\n\
             const G = @implements(*u8, Name);\nconst H = @implements(*u16, Name);\n\
             const I = @implements(*mut u8, Name);"
        ),
        "\
const D: i32 = 10
const E: bool = true
const F: bool = false
const G: bool = true
const H: bool = false
const I: bool = false
"
    );
}

#[test]
fn inferred_generics() {
    // `<..>` parameters are found by matching each parameter's type against its argument's;
    // an untyped literal then takes the type found. `f.<..>` gives the first ones instead.
    let src = "\
trait Big { fn big(&self): bool; }
impl Big for u8 { fn big(&self): bool { *self > 100 } }
fn max<T>(a: T, b: T): T { if a > b { a } else { b } }
fn first<T, const N: usize>(a: [N]T): T { a[0] }
fn len<T, const N: usize>(_a: &[N]T): usize { N }
fn zeroed<T>(): T { 0 }
fn pick<T: Big>(x: T): bool { x.big() }
fn read<T>(p: *T): T { p->* }
const X: u8 = 7;
";
    assert_eq!(
        summary(
            &(src.to_string()
                + "const A = max(9, X);\n\
             const B = { let a: [3]u16 = .{ 4, 5, 6 }; first(a) };\n\
             const C = { let a: [5]i8 = .{ 0; 5 }; len(&a) };\n\
             const D = zeroed.<u32>();\n\
             const E = max.<i64>(3, 4);\n\
             const F = pick(X);\n\
             const G = { let a: [2]u8 = .{ 1, 2 }; first.<u8>(a) };\n\
             const H = { let y: u16 = 300; read(&y as *u16) };\n\
             const I = @typename(@typeof(max.<u8>));")
        ),
        "\
const X: u8 = 7
const A: u8 = 9
const B: u16 = 4
const C: usize = 5
const D: u32 = 0
const E: i64 = 4
const F: bool = false
const G: u8 = 1
const H: u16 = 300
const I: &str = \"fn max.<u8>\"
"
    );
    let errs = |body: &str| errors(&format!("{src}{body}"));
    // Untyped literals alone give `T` their default type.
    assert!(
        summary(&format!(
            "{src}const Y = max(1, 2);\nconst Z = max(1.5, 2);"
        ))
        .ends_with("const Y: i32 = 2\nconst Z: f64 = 2.0\n")
    );
    assert_eq!(
        errs("const Y = zeroed();"),
        ["can't work out `T` for this call to `zeroed`"]
    );
    assert_eq!(
        errs("const Y = pick(1 as u16);"),
        ["the trait bound `u16: Big` is not satisfied"]
    );
    assert_eq!(
        errs("const Y = first(X);"),
        ["`u8` doesn't fit this parameter's type"]
    );
    assert_eq!(
        errs("const Y = max.<u8, u8>(1, 2);"),
        ["`max` takes 1 `<..>` parameter but 2 were given"]
    );
    assert_eq!(
        errs("const Y = X.<u8>;"),
        [
            "`.<..>` gives the parameters of a generic function, struct, enum, or trait, but this is `u8`"
        ]
    );
}

#[test]
fn pointer_types_read_only_by_default() {
    assert_eq!(
        summary(
            "const A = @typename(*u8);\nconst B = @typename(*mut *u8);\nconst C = *u8 == *mut u8;"
        ),
        "const A: &str = \"*u8\"\nconst B: &str = \"*mut *u8\"\nconst C: bool = false\n"
    );
    assert_eq!(
        errors("fn f(): u8 { let x: u8 = 1; let p = &x as *u8; p->* = 2; 0 }\nconst Y = f();"),
        ["cannot assign to data behind a read-only `*` pointer"]
    );
}

#[test]
fn only_core_adds_methods_to_builtin_types() {
    // The impl is reported once and kept, so using it adds no errors.
    assert_eq!(
        errors(
            "impl u8 { fn double(self): u8 { self * 2 } }\nconst X: u8 = 1;\nconst Y = X.double();"
        ),
        ["only `core` can add methods to builtin types"]
    );
    assert_eq!(
        errors("impl<T> []T { fn first(&self): T { self[0] } }\nconst X = 1;"),
        ["only `core` can add methods to builtin types"]
    );
    // A trait is the way to add them anywhere else.
    assert_eq!(
        summary(
            "trait Double { fn double(self): Self; }\nimpl Double for u8 { fn double(self): u8 { self * 2 } }\nconst X: u8 = 21;\nconst Y = X.double();"
        ),
        "const X: u8 = 21\nconst Y: u8 = 42\n"
    );
}

#[test]
fn methods_before_fields_in_calls() {
    // As in Rust: `b.len()` calls the method, `b.len` reads the field, and `(b.f)()` calls
    // a field holding a function.
    assert_eq!(
        summary(
            "struct B { len: usize, f: @typeof(two) }\n\
             impl B { fn len(&self): usize { self.len * 10 } fn f(&self): u8 { 1 } }\n\
             fn two(): u8 { 2 }\n\
             fn make(): B { B { len: 3, f: two } }\n\
             const A = { let b = make(); b.len() };\n\
             const F = { let b = make(); b.len };\n\
             const C = { let b = make(); (b.f)() };\n\
             const D = { let b = make(); b.f() };\n\
             const E = make().len();\n\
             const G = (make().f)();\n\
             const H = { let b = make(); let r = &b; r.len() };"
        ),
        "struct B: size 8, align 8\n    len: usize at 0\n    f: fn two at 8\n\
         const A: usize = 30\nconst F: usize = 3\nconst C: u8 = 2\nconst D: u8 = 1\nconst E: usize = 30\nconst G: u8 = 2\nconst H: usize = 30\n"
    );
}

#[test]
fn generic_modules() {
    // A function returning `mod { .. }` makes a generic module. Its items capture the
    // parameters they use, so the same arguments give the same items.
    let ring = "\
fn Ring(const T: type, const N: usize): module {
    mod {
        pub struct Buf { pub data: [N]T, pub len: usize }
        pub fn capacity(): usize { N }
        pub fn new(): Buf { Buf { data: .{ 0; N }, len: 0 } }
        pub fn push(b: &mut Buf, x: T) { b.data[b.len] = x; b.len += 1; }
        pub mod inner { pub fn elem(): type { T } }
        fn secret(): u8 { 1 }
    }
}
";
    assert_eq!(
        summary(
            &(ring.to_string()
                + "const R = Ring(u8, 16);\n\
               const CAP = R.capacity();\n\
               const SIZE = @sizeof(Ring(u8, 16).Buf);\n\
               const NAME = @typename(R.Buf);\n\
               const SAME = Ring(u8, 16).Buf == R.Buf;\n\
               const DIFF = Ring(u16, 16).Buf == R.Buf;\n\
               const LEN = { let mut b = R.new(); R.push(&mut b, 5); R.push(&mut b, 6); b.len };\n\
               const LIT = { let b = R.Buf { data: .{ 1; 16 }, len: 3 }; b.len };\n\
               const ELEM = R.inner.elem();\n\
               const M = mod { pub fn one(): u8 { 1 } };\n\
               const ONE = M.one();")
        ),
        "\
const R: module = mod Ring(u8, 16)
const CAP: usize = 16
const SIZE: usize = 24
const NAME: &str = \"Ring(u8, 16).Buf\"
const SAME: bool = true
const DIFF: bool = false
const LEN: usize = 2
const LIT: usize = 3
const ELEM: type = u8
const M: module = mod <anonymous module>
const ONE: u8 = 1
"
    );
    let errs = |body: &str| errors(&(ring.to_string() + body));
    assert_eq!(
        errs("const A = Ring(u8, 4).secret();"),
        ["`secret` is private"]
    );
    // `pub(in ..)` works in a module value too.
    let nested = "fn G(const N: u8): module {
        mod {
            pub mod inner { pub(@super) fn h(): u8 { N } }
            pub fn via(): u8 { inner.h() }
        }
    }
    ";
    assert_eq!(
        summary(&(nested.to_string() + "const A = G(3).via();")),
        "const A: u8 = 3\n"
    );
    assert_eq!(
        errors(&(nested.to_string() + "const B = G(3).inner.h();")),
        ["`h` is private"]
    );
    // `inner` uses only `T`, but captures `N` too, like everything in the module.
    assert_eq!(
        errs("const A = Ring(u8, 4).inner.size();"),
        ["cannot find `size` in `Ring(u8, 4).inner`"]
    );
    assert_eq!(
        errs("const A = Ring(u8, 4).capacty();"),
        ["cannot find `capacty` in `Ring(u8, 4)`"]
    );
    // A constant has a value for each instance; a static, one place in memory, can't.
    assert_eq!(
        summary(
            "fn G(const N: usize): module { mod { pub const SIZE = N; } }\nconst A = G(4).SIZE;"
        ),
        "const A: usize = 4\n"
    );
    assert_eq!(
        errors(
            "fn G(const N: usize): module { mod { pub static SIZE: usize = N; } }\nconst A = G(4).SIZE;"
        ),
        ["`SIZE` uses the parameters of the function it's in, which a static can't"]
    );
    assert_eq!(errors("const D: module = 5;"), ["mismatched types"]);

    // Impls in the module work on its types, using the parameters the types carry. Every
    // item captures all the module does, so `P` differs with `N` though it doesn't use it.
    assert_eq!(
        summary(
            "trait Cap { fn cap(&self): usize; }\n\
             fn Pool(const N: usize): module {\n\
                 mod {\n\
                     pub struct P { pub n: u8 }\n\
                     impl P { pub fn new(): Self { Self { n: 0 } } pub fn add(&mut self) { self.n += 1; } }\n\
                     impl @super.Cap for P { fn cap(&self): usize { N } }\n\
                 }\n\
             }\n\
             const A = { let mut p = Pool(8).P.new(); p.add(); p.add(); p.n };\n\
             const B = { let p = Pool(8).P { n: 0 }; p.cap() };\n\
             const C = @implements(Pool(16).P, Cap);\n\
             const D = Pool(8).P == Pool(16).P;"
        ),
        "const A: u8 = 2\nconst B: usize = 8\nconst C: bool = true\nconst D: bool = false\n"
    );
}

#[test]
fn core_is_a_package() {
    // Its name starts a path anywhere, and `@root` is still this package's root.
    assert_eq!(summary("const C = core;"), "const C: module = mod core\n");
    assert_eq!(
        summary(
            "mod m { pub fn f(): u8 { @root.X } }\nconst X: u8 = 7;\nconst Y = m.f();\nuse core.prelude.*;"
        ),
        "const X: u8 = 7\nconst Y: u8 = 7\n"
    );
}

#[test]
fn patterns_through_references() {
    assert_eq!(
        summary(
            "enum Opt { None, Some(u32) }\nstruct P { x: u8, y: u8 }\n\
             fn bump(o: &mut Opt) { if o is .Some(n) { *n += 1; } }\n\
             fn bumped(): Opt { let mut o = Opt.Some(41); bump(&mut o); o }\n\
             fn field(): u8 { let mut p = P { x: 1, y: 2 }; let r = &mut p; let P { y, .. } = r; *y = 20; p.y }\n\
             fn copied(): u32 { let mut o = Opt.Some(5); if &mut o is .Some(&(mut n)) { n += 1; } match o { .Some(n) => n, .None => 0 } }\n\
             fn outer(): u32 { let o = Opt.Some(7); let r = &o; match r { &.Some(n) => n, _ => 0 } }\n\
             fn deep(): u8 { let p = P { x: 3, y: 4 }; let r = &&p; let P { x, .. } = r; *x }\n\
             const BUMPED = bumped();\nconst FIELD = field();\nconst COPIED = copied();\nconst OUTER = outer();\nconst DEEP = deep();"
        ),
        "\
enum Opt: size 8, align 4, repr u8
    None = 0
    Some = 1
struct P: size 2, align 1
    x: u8 at 0
    y: u8 at 1
const BUMPED: Opt = Opt.Some(42)
const FIELD: u8 = 20
const COPIED: u32 = 5
const OUTER: u32 = 7
const DEEP: u8 = 3
"
    );
    assert_eq!(
        errors(
            "enum Opt { None, Some(u32) }\n\
             fn a(): u32 { let o = Opt.Some(1); if &o is .Some(mut n) { n } else { 0 } }\n\
             fn b(): u32 { let o = Opt.Some(1); if &o is .Some(&mut n) { n } else { 0 } }\n\
             fn c(): u32 { let o = Opt.Some(1); if o is &.Some(n) { n } else { 0 } }\n\
             fn d(): u32 { let o = Opt.Some(1); if &o is .Some(n) { *n = 2; } 0 }\n\
             const A = a();\nconst B = b();\nconst C = c();\nconst D = d();"
        ),
        [
            "`mut n` would bind a reference, which can't be `mut`",
            "`&mut` can't match through a `&` reference",
            "mismatched types",
            "cannot assign to data behind a `&` reference",
        ]
    );
}

#[test]
fn tuples_unit_and_never() {
    assert_eq!(
        summary(
            "fn divmod(a: u32, b: u32): (u32, u32) { (a / b, a % b) }\n\
             fn bump(p: &mut (u8, u16)) { let (a, b) = p; *a += 1; *b += 10; }\n\
             fn nested(): u16 { let mut t: ((u8, u16), bool) = ((1, 2), true); t.0.1 = 7; bump(&mut t.0); t.0.1 }\n\
             fn ends(): u8 { let t: (u8, u8, u8, u8) = (1, 2, 3, 4); let (a, .., d) = t; a + d }\n\
             fn forever(): ! { loop {} }\n\
             const DM = divmod(17, 5);\nconst Q = DM.0;\nconst NESTED = nested();\nconst ENDS = ends();\n\
             const U = ();\nconst ONE: (u8,) = (5,);\nconst SZ = @sizeof((u8, u32, u16));\nconst SZ_UNIT = @sizeof(());\n\
             const NAME = @typename(fn(): !);\nconst UNIT_FN = @typename(fn());\nconst RT = &(u8, u16);"
        ),
        "\
const DM: (u32, u32) = (3, 2)
const Q: u32 = 3
const NESTED: u16 = 17
const ENDS: u8 = 5
const U: () = ()
const ONE: (u8,) = (5,)
const SZ: usize = 8
const SZ_UNIT: usize = 0
const NAME: &str = \"fn(): !\"
const UNIT_FN: &str = \"fn()\"
const RT: type = &(u8, u16)
"
    );
    assert_eq!(
        errors(
            "fn bad(): ! { }\nconst A = bad();\n\
             fn short(): u8 { let (a, _b) =(1 as u8, 2 as u8, 3 as u8); a }\nconst B = short();\n\
             const C = (1 as u8, 2 as u8).2;"
        ),
        [
            // The body is `()`: found by the type checker before `bad` runs.
            "mismatched types",
            "this pattern has 2 fields, but the tuple has 3",
            "no field `2` on type `(u8, u8)`",
        ]
    );
}

#[test]
fn floats() {
    assert_eq!(
        summary(
            "const A: f32 = 0.1;\nconst B: f64 = 0.1 + 0.2;\nconst EXACT = 0.1 + 0.2;\nconst THIRD = 1.0 / 3.0;\n\
             const H: f16 = 65504;\nconst Q: f128 = 1.0 / 3.0;\nconst HEX: f64 = 0x1.8p3;\nconst NEGZ: f64 = -0.0;\n\
             const NAN = { let n: f64 = 0.0 as f64 / 0.0; (n == n, n != n, n < n) };\n\
             const INF: f32 = 1.0 / 0.0 as f32;\nconst ZEQ = { let a: f64 = 0.0; a == -a };\n\
             const SAT = (300.7 as u8, -1e10 as i8, -2.9 as i32);\n\
             const NAN_INT = { let n: f32 = 0.0; (n / n) as u32 };\n\
             const TO_F = 16777217 as f32;\nconst NARROW = 0.1 as f64 as f16;\nconst REM: f64 = -7.5 % 2.0;\n\
             const MIXED = { let x: f32 = 1.5; x * 2 + 1 };\nconst SZ = (@sizeof(f16), @alignof(f128));\n\
             const PTR = { let mut x: f64 = 1.0; let p = &mut x; *p += 0.5; x };\n\
             const IN_TUPLE = { let n: f64 = 0.0 as f64 / 0.0; (n, 1) == (n, 1) };"
        ),
        "\
const A: f32 = 0.1
const B: f64 = 0.3
const EXACT: {float} = 0.3
const THIRD: {float} = 0.33333333333333333333...
const H: f16 = 65500.0
const Q: f128 = 0.3333333333333333333333333333333333
const HEX: f64 = 12.0
const NEGZ: f64 = -0.0
const NAN: (bool, bool, bool) = (false, true, false)
const INF: f32 = inf
const ZEQ: bool = true
const SAT: (u8, i8, i32) = (255, -128, -2)
const NAN_INT: u32 = 0
const TO_F: f32 = 16777216.0
const NARROW: f16 = 0.1
const REM: f64 = -1.5
const MIXED: f32 = 4.0
const SZ: (usize, usize) = (2, 16)
const PTR: f64 = 1.5
const IN_TUPLE: bool = false
"
    );
    assert_eq!(
        errors(
            "const BIG: f32 = 1e39;\nconst DIV = 1.0 / 0.0;\nconst MIX = { let x: u8 = 1; x + 1.5 };\n\
             const WIDE: f16 = 65520;\nconst SHIFT = { let x: f32 = 1.0; x << 1 };"
        ),
        [
            "literal out of range for `f32`",
            "attempt to divide `1.0` by zero",
            "mismatched types",
            "literal out of range for `f16`",
            // "`f32` and `{integer}` can't be used together with `<<`"
            "mismatched types",
        ]
    );
}

#[test]
fn modules() {
    assert_eq!(
        summary(
            "mod shapes {\n\
                 pub enum Kind { Circle, Square }\n\
                 pub struct Shape { pub kind: Kind, pub size: u8 }\n\
                 pub fn area(s: Shape): u16 { match s.kind { .Circle => 3 * s.size as u16 * s.size as u16, .Square => s.size as u16 * s.size as u16 } }\n\
             }\n\
             use shapes.{Shape, area};\n\
             const A = area(Shape { kind: .Square, size: 4 });\n\
             const B = match shapes.Kind.Circle { shapes.Kind.Circle => 1, _ => 2 };\n\
             const NAME = @typename(Shape);"
        ),
        "\
enum shapes.Kind: size 1, align 1, repr u8
    Circle = 0
    Square = 1
struct shapes.Shape: size 2, align 1
    kind: shapes.Kind at 0
    size: u8 at 1
const A: u16 = 16
const B: {integer} = 1
const NAME: &str = \"shapes.Shape\"
"
    );
    // A module is a value of type `module`.
    assert_eq!(
        summary("mod m {}\nconst M = m;"),
        "const M: module = mod m\n"
    );
}

#[test]
fn function_pointers_while_compiling() {
    // Stored in memory, a pointer to a function reads back as the function.
    assert_eq!(
        summary(
            "fn one(): u8 { 1 }\nfn two(): u8 { 2 }\n\
             fn pick(i: usize): u8 { let t: [2]fn(): u8 = .{ one, two }; let p = &t; p[i]() }\n\
             fn via(f: fn(): u8): u8 { let mut g = f; g = if g() == 1 { two } else { one }; g() }\n\
             const A = pick(1);\nconst B = via(one);"
        ),
        "const A: u8 = 2\nconst B: u8 = 2\n"
    );
    // A static holding one, read through a pointer to it; and a constant, which becomes a
    // pointer where it's used.
    assert_eq!(
        summary(
            "fn two(): u8 { 2 }\nstatic P: fn(): u8 = two;\nfn call(): u8 { let p = &P; (*p)() }\nconst C = call();"
        ),
        "static P: fn(): u8 = fn two\nconst C: u8 = 2\n"
    );
    assert_eq!(
        summary(
            "fn two(): u8 { 2 }\nconst P: fn(): u8 = two;\nfn call(): u8 { let p = &P; (*p)() }\nconst C = call();"
        ),
        "const P: fn(): u8 = fn two\nconst C: u8 = 2\n"
    );
    assert_eq!(
        errors(
            "fn one(): u8 { 1 }\nfn addr(): usize { let f: fn(): u8 = one; f as usize }\nconst A = addr();"
        ),
        ["a function's address isn't known while compiling"]
    );
}

#[test]
fn equality_while_compiling() {
    // The same checks as the compiled program's: all hold.
    let src = format!(
        "{}\nconst ALL = equality();",
        crate::codegen::tests::EQUALITY
    );
    assert!(
        summary(&src).ends_with("const ALL: u32 = 32767\n"),
        "{}",
        summary(&src)
    );
    // `dyn` values can't be compared, so neither can references to them.
    assert_eq!(
        errors("trait T {}\nstruct S { r: &dyn T }\nfn f(a: S, b: S): bool { a == b }"),
        ["binary operation `==` cannot be applied to type `S`"]
    );
}

#[test]
fn niches_while_compiling() {
    // The same checks as the compiled program's: all hold.
    let src = format!("{}\nconst ALL = niches();", crate::codegen::tests::NICHES);
    assert!(
        summary(&src).ends_with("const ALL: u32 = 2047\n"),
        "{}",
        summary(&src)
    );
}

#[test]
fn generic_traits_while_compiling() {
    let src = format!(
        "{}\nconst ALL = generic_traits();",
        crate::codegen::tests::GENERIC_TRAITS
    );
    assert!(
        summary(&src).ends_with("const ALL: i32 = 81\n"),
        "{}",
        summary(&src)
    );
}

#[test]
fn derefs_while_compiling() {
    let src = format!("{}\nconst ALL = derefs();", crate::codegen::tests::DEREFS);
    assert!(
        summary(&src).ends_with("const ALL: i32 = 226\n"),
        "{}",
        summary(&src)
    );
}

#[test]
fn supertraits_while_compiling() {
    let src = format!(
        "{}\nconst ALL = supertraits();",
        crate::codegen::tests::SUPERTRAITS
    );
    assert!(
        summary(&src).ends_with("const ALL: u32 = 732\n"),
        "{}",
        summary(&src)
    );
}

#[test]
fn rtti_while_compiling() {
    let src = format!("{}\nconst ALL = rtti();", crate::codegen::tests::RTTI);
    assert!(
        summary(&src).ends_with("const ALL: u32 = 1066\n"),
        "{}",
        summary(&src)
    );
}

#[test]
fn trait_members_while_compiling() {
    let src = format!(
        "{}\nconst ALL = trait_members();",
        crate::codegen::tests::TRAIT_MEMBERS
    );
    assert!(
        summary(&src).ends_with("const ALL: u32 = 446\n"),
        "{}",
        summary(&src)
    );
}

#[test]
fn dyns_while_compiling() {
    let src = format!("{}\nconst ALL = dyns();", crate::codegen::tests::DYNS);
    assert!(
        summary(&src).ends_with("const ALL: u32 = 158\n"),
        "{}",
        summary(&src)
    );
}

#[test]
fn operators_while_compiling() {
    let src = format!(
        "{}\nconst ALL = operators();",
        crate::codegen::tests::OPERATORS
    );
    assert!(
        summary(&src).ends_with("const ALL: i32 = 35\n"),
        "{}",
        summary(&src)
    );
    let builtin = "use core.ops.{Add, Neg, Shl, BitAnd, Not};\n\
                   const A = @implements(i32, Add);\nconst B = @implements(u32, Neg);\n\
                   const C = @implements(u8, Shl.<u64>);\nconst D = @implements(bool, BitAnd);\n\
                   const E = @implements(f32, Not);\nconst F = @implements(i8, Add.<i16>);\nconst T = u16.Output;";
    assert_eq!(
        summary(builtin),
        "const A: bool = true\nconst B: bool = false\nconst C: bool = true\nconst D: bool = true\n\
         const E: bool = false\nconst F: bool = false\nconst T: type = u16\n"
    );
}

#[test]
fn default_methods_while_compiling() {
    let src = format!(
        "{}\nconst ALL = defaults();",
        crate::codegen::tests::DEFAULTS
    );
    assert!(
        summary(&src).ends_with("const ALL: i32 = 11\n"),
        "{}",
        summary(&src)
    );
}

#[test]
fn pattern_types_while_compiling() {
    // The same checks as the compiled program's: all hold.
    let src = format!(
        "{}\nconst ALL = patterns();",
        crate::codegen::tests::PATTERNS
    );
    assert!(
        summary(&src).ends_with("const ALL: u32 = 127\n"),
        "{}",
        summary(&src)
    );
    // Shown as written, ranges merged and sorted.
    assert_eq!(
        summary(
            "const A: type = u8 is 5 | 0..=3 | 4;\nconst B: type = i8 is ..=-1 | 10..;\nconst C: type = u8 is _;"
        ),
        "const A: type = u8 is ..=5\nconst B: type = i8 is ..=-1 | 10..\nconst C: type = u8\n"
    );
    assert_eq!(
        errors(
            "fn check(n: u32): u32 is 1..=9 { n as (u32 is 1..=9) }\n\
             const X = check(10);\n\
             const Y: u8 is 1..=9 = 0;\n\
             const Z: type = u8 is 300;\n\
             const W: type = bool is true;\n\
             const V: type = u8 is 3 | 4..=2;"
        ),
        [
            "`10` isn't a value of `u32 is 1..=9`",
            "`0` isn't a value of `u8 is 1..=9`",
            "`300` isn't a `u8`",
            "`bool` can't be narrowed by a pattern",
        ]
    );
}

#[test]
fn enum_casts_while_compiling() {
    assert_eq!(
        summary(
            "enum E: i8 { A = -1, B = 5, C }\n\
             fn code(e: E): i32 { e as i32 }\n\
             const X = code(E.C);\nconst Y = E.A as u8;"
        ),
        "enum E: size 1, align 1, repr i8\n    A = -1\n    B = 5\n    C = 6\nconst X: i32 = 6\nconst Y: u8 = 255\n"
    );
}

#[test]
fn private_fields_and_items_while_compiling() {
    let m = "mod m {\n\
                 pub struct S { pub a: u8, b: u8 }\n\
                 impl S {\n\
                     pub const ONE: u8 = 1;\n\
                     const TWO: u8 = 2;\n\
                     pub fn make(): S { S { a: 1, b: 2 } }\n\
                     fn secret(&self): u8 { self.b }\n\
                 }\n\
                 pub const V = S { a: 3, b: 4 };\n\
             }\n";
    assert_eq!(
        summary(&(m.to_string() + "const A = m.V.a;\nconst O = m.S.ONE;\nconst M = m.S.make().a;")),
        "struct m.S: size 2, align 1\n    a: u8 at 0\n    b: u8 at 1\n\
         const m.V: m.S = m.S { a: 3, b: 4 }\nconst A: u8 = 3\nconst O: u8 = 1\nconst M: u8 = 1\n"
    );
    let errs = |body: &str| errors(&(m.to_string() + body));
    assert_eq!(errs("const B = m.V.b;"), ["field `b` of `m.S` is private"]);
    assert_eq!(
        errs("const L = m.S { a: 1, b: 2 };"),
        ["field `b` of `m.S` is private"]
    );
    assert_eq!(
        errs("const T = m.S.TWO;"),
        ["associated item `TWO` of `m.S` is private"]
    );
    assert_eq!(
        errs("const F = m.S.secret;"),
        ["method `secret` of `m.S` is private"]
    );
    assert_eq!(
        errs("const X = m.V.secret();"),
        ["method `secret` of `m.S` is private"]
    );
    assert_eq!(
        errs("const P = match m.V { m.S { b, .. } => b };"),
        ["field `b` of `m.S` is private"]
    );
}

#[test]
fn parameter_patterns() {
    assert_eq!(
        summary(
            "struct P { x: u8, y: u8 }\n\
             fn first((x, _): (u8, u8)): u8 { x }\n\
             fn sum(P { x, y }: P): u8 { x + y }\n\
             fn bump(mut n: u8): u8 { n += 1; n }\n\
             fn via_ref(&(a, b): &(u8, u8)): u8 { a * b }\n\
             const FIRST = first((3, 4));\nconst SUM = sum(P { x: 5, y: 6 });\nconst BUMP = bump(1);\n\
             const VIA_REF = via_ref(&(3, 7));\nconst FN_TY = @typename(fn((u8, u8), x: u8): u8);"
        ),
        "\
struct P: size 2, align 1
    x: u8 at 0
    y: u8 at 1
const FIRST: u8 = 3
const SUM: u8 = 11
const BUMP: u8 = 2
const VIA_REF: u8 = 21
const FN_TY: &str = \"fn((u8, u8), u8): u8\"
"
    );
}

#[test]
fn pointer_errors() {
    assert_eq!(
        errors(
            "fn dangle(): &u32 { let x: u32 = 5; &x }\n\
             fn use_it(): u32 { let p = dangle(); *p }\n\
             const A = use_it();\nconst B: &u32 = dangle();"
        ),
        [
            "dangling pointer: `x` no longer exists",
            "the value of `B` points to `x`, which no longer exists"
        ]
    );
    assert_eq!(
        errors(
            "fn oob(): u32 { let x: u16 = 1; let p = &x as *u16 as *u32; p->* }\n\
             fn vga(): u16 { let p = 0xb8000 as *u16; p->* }\n\
             fn null(): u8 { let p = 0 as *u8; p->* }\n\
             fn addr(): usize { let x: u8 = 1; &x as *u8 as usize }\n\
             const A = oob();\nconst B = vga();\nconst C = null();\nconst D = addr();"
        ),
        [
            "out-of-bounds pointer use",
            "address 0xb8000 can't be accessed while compiling",
            "null pointer dereference",
            "pointers can't be turned into integers while compiling",
        ]
    );
    assert_eq!(
        errors(
            "static T: [2]u8 = .{ 1, 2 };\n\
             fn not_mut(): u8 { let x: u8 = 1; let p = &mut x; *p }\n\
             fn shared(): u8 { let mut x: u8 = 1; let p = &x; *p = 2; x }\n\
             fn global(): u8 { let p = &T[0] as *u8 as *mut u8; p->* = 5; T[0] }\n\
             fn star_raw(): u8 { let x: u8 = 1; let p = &x as *u8; *p }\n\
             const A = not_mut();\nconst B = shared();\nconst C = global();\nconst D = star_raw();"
        ),
        [
            "cannot borrow `x` as mutable, as it is not declared as mutable",
            "cannot assign to data behind a `&` reference",
            "can't modify static `T` while compiling",
            "`*` can't dereference the raw pointer type `*u8`",
        ]
    );
    // Padding is uninitialized, and a stored pointer's bytes can't be read as integers.
    assert_eq!(
        errors(
            "struct S { a: u8, b: u32 }\n\
             fn padding(): u8 { let s = S { a: 1, b: 2 }; let p = &s as *S as *[8]u8; p->*[5] }\n\
             fn ptr_bytes(): u8 { let x: u8 = 1; let p = &x; let pp = &p as *&u8 as *u8; pp->* }\n\
             const A = padding();\nconst B = ptr_bytes();"
        ),
        [
            "reading uninitialized memory",
            "can't read part of a pointer as plain bytes while compiling"
        ]
    );
}

#[test]
fn builtins() {
    assert_eq!(
        summary(
            "trait Dev {}\nstruct Disk {}\nimpl Dev for Disk {}\n\
             const YES = @implements(Disk, Dev);\nconst NO = @implements(u8, Dev);\n\
             const DYN = @implements(dyn Dev, Dev);\nconst T = @typeof(1 as u16);"
        ),
        "\
struct Disk: size 0, align 1
const YES: bool = true
const NO: bool = false
const DYN: bool = true
const T: type = u16
"
    );
    let (_, diags) = check(
        "fn check(const n: u8) { if n > 3 { @compile_error(\"too big\") } }\nconst { check(5); }",
    );
    assert_eq!(diags[0].msg, "too big");
    assert_eq!(diags[0].children[0].msg, "inside `check`, called here");

    let (_, diags) = check("const S = @size_of(u8);");
    assert_eq!(diags[0].msg, "unknown builtin `@size_of`");
    assert_eq!(
        diags[0].children[0].msg,
        "a builtin with a similar name exists: `@sizeof`"
    );
}

#[test]
fn runaway_evaluation_stops() {
    assert_eq!(errors("const { loop {} }"), ["evaluation took too long"]);
    assert_eq!(
        errors("fn f(n: u32): u32 { f(n + 1) }\nconst X = f(0);"),
        ["reached the call depth limit while compiling"]
    );
}

#[test]
fn defer_runs_as_blocks_are_left() {
    assert_eq!(
        summary(
            "fn order(): u32 {\n\
                 let mut log: u32 = 0;\n\
                 { defer log = log * 10 + 1; defer { log = log * 10 + 2; } log = log * 10 + 3; }\n\
                 log\n\
             }\n\
             fn early(c: bool, out: &mut u32): u32 { defer *out += 100; if c { return 1; } 2 }\n\
             fn early_both(): u32 { let mut out: u32 = 0; let a = early(true, &mut out); let b = early(false, &mut out); a * 10 + b + out }\n\
             fn loops(): u32 { let mut n: u32 = 0; for i in 0..5 { defer n += 1; if i == 3 { break; } if i == 1 { continue; } } n }\n\
             fn value_first(): u32 { let mut x: u32 = 1; let y = { defer x = 50; x }; y * 1000 + x }\n\
             fn unreached(): u32 { let mut x: u32 = 0; { if true { return x; } defer x = 9; } x }\n\
             const ORDER = order();\nconst EARLY = early_both();\nconst LOOPS = loops();\n\
             const VALUE = value_first();\nconst UNREACHED = unreached();"
        ),
        "\
const ORDER: u32 = 321
const EARLY: u32 = 212
const LOOPS: u32 = 4
const VALUE: u32 = 1050
const UNREACHED: u32 = 0
"
    );
    assert_eq!(errors("fn f() { defer 1 + true; }"), ["mismatched types"]);
}

/// Each `R` adds its `id` to a log as it's dropped, so the log shows what was dropped, in
/// what order.
const DROP_LOG: &str = "struct Log { v: u32 }\n\
                        struct R { id: u32, log: &mut Log }\n\
                        impl Drop for R { fn drop(&mut self) { self.log.v = self.log.v * 10 + self.id; } }\n\
                        impl R { fn id(&self): u32 { self.id } fn consume(self): u32 { self.id } }\n\
                        struct Two { a: R, b: R }\n\
                        enum E { A(R, R), B(u32) }\n\
                        fn take(_r: R) {}\n";

/// The globals of [`summary`]'s, without the layouts of the types.
fn globals(src: &str) -> String {
    let globals = ["const ", "static "];
    summary(src)
        .lines()
        .filter(|l| globals.iter().any(|g| l.starts_with(g)))
        .map(|l| format!("{l}\n"))
        .collect()
}

#[test]
fn values_are_dropped_while_compiling() {
    // Each function makes a log, drops `R`s that write to it, and gives what was written.
    let f = |name: &str, body: &str| {
        format!(
            "fn {name}(): u32 {{ let mut log = Log {{ v: 0 }}; {{ {body} }} log.v }}\nconst {} = {name}();\n",
            name.to_uppercase()
        )
    };
    let r = |id: u32| format!("R {{ id: {id}, log: &mut log }}");
    let two = format!("Two {{ a: {}, b: {} }}", r(1), r(2));
    let src = [
        // Newest first.
        f(
            "scope_end",
            &format!("let _a = {}; let _b = {};", r(1), r(2)),
        ),
        // Moved into `take`, and dropped there.
        f(
            "moved",
            &format!("let a = {}; let _b = {}; take(a);", r(1), r(2)),
        ),
        // Moved on one path only.
        f(
            "maybe",
            &format!(
                "let a = {}; let _b = {}; let c = true; if c {{ take(a); }}",
                r(1),
                r(2)
            ),
        ),
        f(
            "maybe_not",
            &format!(
                "let a = {}; let _b = {}; let c = false; if c {{ take(a); }}",
                r(1),
                r(2)
            ),
        ),
        // The old value as a new one is assigned, the new one when its scope ends.
        f(
            "reassign",
            &format!("let mut a = {}; a = {}; take(a);", r(1), r(2)),
        ),
        // A temporary at the end of its statement.
        f(
            "temporary",
            &format!("let _a = {}; let _n = {}.id;", r(1), r(3)),
        ),
        // What's left of something partly moved.
        f("partial", &format!("let t = {two}; take(t.a);")),
        f(
            "matched",
            &format!("let t = {two}; match t {{ Two {{ a, b: _ }} => take(a) }}"),
        ),
        // A guard that fails moves nothing.
        f(
            "guarded",
            &format!(
                "let t = {two}; match t {{ Two {{ a, b: _ }} if a.id == 5 => take(a), Two {{ a, b: _ }} => take(a) }}"
            ),
        ),
        // `defer`s run in turn with the drops.
        f(
            "deferred",
            &format!(
                "let _a = {}; defer log.v = log.v * 10 + 9; let _b = {};",
                r(1),
                r(2)
            ),
        ),
        // An iteration's own.
        f(
            "looped",
            "for i in 1..4 { let _r = R { id: i, log: &mut log }; }",
        ),
        // `&self` borrows, `self` moves; comparing moves nothing.
        f(
            "receivers",
            &format!(
                "let a = {}; let b = {}; let _n = a.id() + b.consume();",
                r(1),
                r(3)
            ),
        ),
        f(
            "compared",
            &format!(
                "let a = {}; let b = {}; let _same = a.id == b.id; let _t = @typeof(a);",
                r(1),
                r(2)
            ),
        ),
        // In memory, once its address is taken.
        f(
            "mem_partial",
            &format!("let t = {two}; let _p = &t; take(t.a);"),
        ),
        f(
            "mem_enum",
            &format!(
                "let e = E.A({}, {}); let _p = &e; match e {{ .A(x, _) => take(x), .B(_) => {{}} }}",
                r(1),
                r(2)
            ),
        ),
        f(
            "mem_whole",
            &format!("let a = {}; let _p = &a; take(a);", r(1)),
        ),
    ];
    assert_eq!(
        globals(&format!("{DROP_LOG}{}", src.concat())),
        "\
const SCOPE_END: u32 = 21
const MOVED: u32 = 12
const MAYBE: u32 = 12
const MAYBE_NOT: u32 = 21
const REASSIGN: u32 = 12
const TEMPORARY: u32 = 31
const PARTIAL: u32 = 12
const MATCHED: u32 = 12
const GUARDED: u32 = 12
const DEFERRED: u32 = 291
const LOOPED: u32 = 123
const RECEIVERS: u32 = 31
const COMPARED: u32 = 21
const MEM_PARTIAL: u32 = 12
const MEM_ENUM: u32 = 12
const MEM_WHOLE: u32 = 1
"
    );
}

#[test]
fn moves_are_checked_as_code_runs() {
    // A global's value is kept, but the temporaries made for it are dropped.
    let bomb = "struct Bomb { n: u8 }\n\
                impl Drop for Bomb { fn drop(&mut self) { @compile_error(\"dropped\"); } }\n\
                struct P { a: Bomb, b: u8 }\n";
    assert_eq!(
        errors(&format!("{bomb}static KEPT: Bomb = Bomb {{ n: 1 }};")),
        Vec::<String>::new()
    );
    assert_eq!(
        errors(&format!("{bomb}const N = Bomb {{ n: 1 }}.n;")),
        ["dropped"]
    );
    assert_eq!(
        errors(&format!(
            "{bomb}static KEPT: Bomb = Bomb {{ n: 1 }};\nconst MOVED = KEPT;"
        )),
        ["cannot move out of static `KEPT`"]
    );
    // What isn't type-checked before it runs is checked as it runs: these functions are
    // only made when called.
    let run = |body: &str| {
        errors(&format!(
            "{bomb}fn f(const N: u8): u8 {{ let p = P {{ a: Bomb {{ n: N }}, b: 0 }}; {body} 0 }}\nconst X = f(1);"
        ))
    };
    assert_eq!(
        run("let _a = p.a; let _b = p.a;"),
        ["use of moved value: `p.a`"]
    );
    assert_eq!(
        run("let _a = p.a; let _p = p;"),
        ["use of partially moved value: `p`"]
    );
    assert_eq!(
        run("let _a = p.a; let _r = &p;"),
        ["borrow of partially moved value: `p`"]
    );
    assert_eq!(
        run("let r = &p; let _a = r.a;"),
        ["cannot move out of a value behind a `&` reference"]
    );
    assert_eq!(run("let _a = p.a; let _b = p.b;"), ["dropped"]);
}

#[test]
fn tuple_structs() {
    assert_eq!(
        globals(
            "struct P(u8, u16);\nstruct U();\nstruct W(P, u8);\n\
             fn sum(p: P): u16 { p.0 as u16 + p.1 }\n\
             fn unpack(w: W): u16 { match w { W(P(a, b), c) => a as u16 + b + c as u16 } }\n\
             fn unit(): U { U() }\n\
             const A = P(1, 2);\nconst B = sum(P(3, 4));\nconst C = unpack(W(P(1, 2), 3));\nconst D = unit();\nconst E = A.1;"
        ),
        "\
const A: P = P(1, 2)
const B: u16 = 7
const C: u16 = 6
const D: U = U()
const E: u16 = 2
"
    );
    assert_eq!(
        errors(
            "struct P(u8);\nconst X = P(1, 2);\nfn f(p: P): u8 { match p { P(a, _b) => a } }\n\
             fn g(): P { P(1, 2) }"
        ),
        [
            "this struct takes 1 field but 2 fields were supplied",
            "this pattern has 2 fields, but the struct has 1",
            "this struct takes 1 field but 2 fields were supplied",
        ]
    );
}

/// Generic structs and enums, for [`generic_structs_and_enums`].
const GENERIC_ADTS: &str = "\
enum Maybe<T> { Just(T), Nothing }
struct Pair<A, B> { a: A, b: B }
struct Wrapper<T>(T);
struct Buf<const N: usize> { data: [N]u8 }
enum Tree<T> { Leaf(T), Node(*Self, *Self) }
impl<T> Maybe.<T> {
    fn unwrap_or(self, default: T): T { match self { .Just(x) => x, .Nothing => default } }
    fn is_just(&self): bool { self is .Just(_) }
}
impl<T> Wrapper.<T> { fn get(self): T { self.0 } }
impl<const N: usize> Buf.<N> { fn cap(&self): usize { N } }
trait Count { fn count(&self): usize; }
impl<T> Count for Tree.<T> {
    fn count(&self): usize { match self { .Leaf(_) => 1, .Node(..) => 2 } }
}
fn first<A, B>(p: Pair.<A, B>): A { p.a }
";

#[test]
fn generic_structs_and_enums() {
    // Each instance's parameters are given, or worked out from what's expected or from the
    // fields' values; patterns get them from what they match.
    let run = "fn run(): u32 {
        let x: Maybe.<u8> = .Just(5);
        let y: Maybe.<u8> = Maybe.Nothing;
        let z = Maybe.Just(7 as u16);
        let w = Wrapper(3 as u32);
        let p = Pair { a: 1 as u8, b: true };
        let q: Pair.<u16, bool> = Pair { a: 2, b: false };
        let m = match z { Maybe.Just(v) => v, Maybe.Nothing => 0 };
        let Wrapper(inner) = w;
        x.unwrap_or(0) as u32 + y.unwrap_or(10) as u32 + m as u32 + inner + first(p) as u32
            + q.a as u32 + w.get() + if z.is_just() { 100 } else { 0 }
    }
    fn holder<T>(x: T): T {
        struct Box1<U> { t: T, u: U };
        let b = Box1 { t: x, u: 3 as u8 };
        b.t
    }\n";
    let globals_src = "\
const A = run();
const B = Maybe.Just(5);
const C: Maybe.<u8> = .Nothing;
const D = Pair { a: 1, b: 'x' };
const E = Wrapper(Maybe.Just(true));
const F = Maybe.<u64>.Just(9).unwrap_or(1);
const G = Buf { data: [4]u8 { 0; 4 } }.cap() + Buf.<8> { data: .{ 0; 8 } }.cap();
const H = Tree.Leaf(1 as u8).count();
const I = holder(5 as u16);
const J = @typename(Tree.<u8>);
const K = @sizeof(Tree.<u8>);
";
    assert_eq!(
        globals(&format!("{GENERIC_ADTS}{run}{globals_src}")),
        "\
const A: u32 = 131
const B: Maybe.<i32> = Maybe.<i32>.Just(5)
const C: Maybe.<u8> = Maybe.<u8>.Nothing
const D: Pair.<i32, char> = Pair.<i32, char> { a: 1, b: 'x' }
const E: Wrapper.<Maybe.<bool>> = Wrapper.<Maybe.<bool>>(Maybe.<bool>.Just(true))
const F: u64 = 9
const G: usize = 12
const H: usize = 1
const I: u16 = 5
const J: &str = \"Tree.<u8>\"
const K: usize = 24
"
    );
    // A generic `Drop` impl drops each instance.
    assert_eq!(
        globals(&format!(
            "{DROP_LOG}struct N<T> {{ v: T, log: &mut Log }}\n\
             impl<T> Drop for N.<T> {{ fn drop(&mut self) {{ self.log.v = self.log.v * 10 + 1; }} }}\n\
             fn f(): u32 {{ let mut log = Log {{ v: 0 }}; {{ let _a = N {{ v: 1 as u8, log: &mut log }}; \
             let _b = N.<bool> {{ v: true, log: &mut log }}; }} log.v }}\nconst A = f();"
        )),
        "const A: u32 = 11\n"
    );
}

#[test]
fn generic_struct_and_enum_errors() {
    let errs = |body: &str| errors(&format!("{GENERIC_ADTS}{body}"));
    assert_eq!(
        errs("const X: Maybe = .Nothing;"),
        ["missing 1 `<..>` parameter for `Maybe`"]
    );
    assert_eq!(
        errs("const X = Maybe.Nothing;"),
        ["can't work out `T` for `Maybe`"]
    );
    assert_eq!(
        errs("fn f() { let _x = Maybe.Nothing; }"),
        ["can't work out `T` for `Maybe`"]
    );
    assert_eq!(
        errs("const X = Pair { a: 1 };"),
        ["can't work out `B` for `Pair`"]
    );
    assert_eq!(
        errs("const X: Maybe.<u8, u16> = .Nothing;"),
        ["`Maybe` takes 1 `<..>` parameter but 2 were given"]
    );
    assert_eq!(
        errs("const X: Maybe.<u8> = Maybe.Just(300);"),
        ["literal out of range for `u8`"]
    );
    assert_eq!(
        errs("struct P<T> { p: *T }\nfn f() { let _p = P { p: 5 as u8 }; }"),
        ["`u8` doesn't fit this field's type"]
    );
    assert_eq!(
        errs("fn f(m: Maybe.<u8>): u8 { match m { Wrapper(x) => x } }"),
        ["mismatched types"]
    );
    assert_eq!(
        errs("fn f() { let _w = Wrapper(1, 2); }"),
        ["this struct takes 1 field but 2 fields were supplied"]
    );
    assert_eq!(
        errs("const X = @sizeof(Maybe);"),
        ["missing 1 `<..>` parameter for `Maybe`"]
    );
    assert_eq!(
        errs("const X = 5.<u8>;"),
        [
            "`.<..>` gives the parameters of a generic function, struct, enum, or trait, but this is `{integer}`"
        ]
    );
}

#[test]
fn imported_variants() {
    // `use Enum.Variant` and `use Enum.*`; a lone imported variant in a pattern is the
    // variant, not a binding. A generic enum's variant gets its `<..>` parameters as
    // `Maybe.Just` would.
    assert_eq!(
        globals(
            "enum Maybe<T> { Just(T), Nothing }\n\
             enum Color { Red, Green, Rgb(u8, u8, u8) }\n\
             use Maybe.{Just, Nothing};\nuse Color.*;\n\
             mod shapes { pub enum Side { Left, Right } pub use Side.Left; }\nuse shapes.Left;\n\
             fn get(m: Maybe.<u8>): u8 { match m { Just(x) => x, Nothing => 0 } }\n\
             fn color(c: Color): u8 { match c { Red => 1, Green => 2, Rgb(r, _, _) => r } }\n\
             fn inner(): u32 {\n\
                 use Maybe.*;\n\
                 let x: Maybe.<u32> = Nothing;\n\
                 (match Just(3 as u32) { Just(v) => v, Nothing => 9 }) + if x is Nothing { 10 } else { 0 }\n\
             }\n\
             const A = get(Just(7)) + get(Nothing);\nconst B = color(Rgb(9, 0, 0)) + color(Green);\n\
             const C = Just(5);\nconst D: Maybe.<bool> = Nothing;\nconst E = inner();\nconst F = Left;"
        ),
        "\
const A: u8 = 7
const B: u8 = 11
const C: Maybe.<i32> = Maybe.<i32>.Just(5)
const D: Maybe.<bool> = Maybe.<bool>.Nothing
const E: u32 = 13
const F: shapes.Side = shapes.Side.Left
"
    );
}

#[test]
fn named_definitions_in_blocks_are_unit() {
    // Like a `let`, so they need no `;`.
    assert_eq!(
        globals(
            "fn f(): u8 {\n    fn helper(): u8 { 40 }\n    struct S { a: u8 }\n    let s = S { a: 2 };\n    helper() + s.a\n}\n\
             const A = f();"
        ),
        "const A: u8 = 42\n"
    );
}

#[test]
fn signatures_are_checked() {
    assert_eq!(errors("fn f(_x: 5) {}"), ["expected a type, found `5`"]);
    // Generic signatures wait until they're called.
    summary("fn f(const n: u8, _x: [n]u8) {}");
}

#[test]
fn byte_and_c_strings() {
    // A byte string is a `&[N]u8`; a C string a `*u8` to its bytes, then a NUL.
    assert_eq!(
        summary(
            "const B = b\"hi\\xff\";\nconst L = B.len();\nconst F = B[2];\nconst X = b'\\n';\n\
             const C = c\"h\u{e9}\";\nconst D = C->*;\nconst NUL = C.add(3)->*;\n\
             const N = match X { b'a'..=b'z' => 1, b'\\n' => 2, _ => 3 };\nconst S: &[]u8 = b\"slice\";"
        ),
        "const B: &[3]u8 = &b\"hi\\xff\"\nconst L: usize = 3\nconst F: u8 = 255\nconst X: u8 = 10\n\
         const C: *u8 = &c\"h\\xc3\\xa9\"\nconst D: u8 = 104\nconst NUL: u8 = 0\nconst N: {integer} = 2\n\
         const S: &[]u8 = &b\"slice\"[..5]\n"
    );
    assert_eq!(
        errors("const C = c\"hi\";\nconst { C.add(3)->*; }"),
        ["out-of-bounds pointer use"; 1]
    );
}

#[test]
fn const_blocks_and_arguments_are_worked_out_on_their_own() {
    // With the compile-time locals they use, and the type wanted of them: `0.1` and `0.2`
    // are each an `f64`.
    assert_eq!(
        summary(
            "fn sq(n: u32): u32 { n * n }\n\
             fn get<const N: u32>(): u32 { const { sq(N) + 1 } }\n\
             fn twice(const n: u32): u32 { n * 2 }\n\
             fn user(): u32 { let K = 3; twice(K + 1) + const { sq(K) } }\n\
             fn floaty(): f64 { const { 0.1 + 0.2 } }\n\
             fn outer<const N: u32>(): u32 { fn inner(): u32 { N * 2 } const { inner() + 1 } }\n\
             const A = get.<4>();\nconst B = user();\nconst C = floaty();\nconst E = outer.<4>();"
        ),
        "const A: u32 = 17\nconst B: u32 = 17\nconst C: f64 = 0.3\nconst E: u32 = 9\n"
    );
    assert_eq!(
        errors("fn f(): u32 { const { 1 + true } }\nconst X = f();"),
        ["mismatched types"]
    );
    assert_eq!(
        errors("fn f(x: u32): u32 { const { x } }\nconst X = f(1);"),
        ["`x` isn't known while compiling"]
    );
    assert_eq!(
        errors("fn t(const n: u8): u8 { n }\nfn g(): u8 { t(200 + 100) }\nconst X = g();"),
        ["literal out of range for `u8`"]
    );
    // Worked out once for the values it uses, which its errors name.
    assert_eq!(
        errors_with_notes(
            "fn h<const N: u32>(): u32 { const { 10 / N } }\nconst X = h.<5>();\nconst Y = h.<0>();"
        ),
        ["attempt to divide `10` by zero", "  in `h`, with `N = 0`"]
    );
}

#[test]
fn types_with_parts_that_run_code() {
    // In signatures, field types, impl headers, `where` clauses, and array lengths, the
    // parts that run code are worked out on their own.
    assert_eq!(
        summary(
            "fn sq(n: usize): usize { n * n }\n\
             fn Vec(const T: type): type { struct { data: *T, len: usize } }\n\
             fn pad<const N: usize>(x: [N + 1]u8): [sq(N)]u8 { .{ x[0]; sq(N) } }\n\
             struct Twice<const N: usize> { d: [N * 2]u8 }\n\
             trait Name { fn name(&self): u32; }\n\
             impl Name for [2 + 1]u8 { fn name(&self): u32 { 3 } }\n\
             impl Name for Vec(u8) { fn name(&self): u32 { 8 } }\n\
             fn small<T>(_x: T): usize where @sizeof(T) <= 2 * 2 { @sizeof(T) }\n\
             fn pos<const N: usize>(): usize where N - 1 < 10 { N }\n\
             fn local<const N: usize>(): usize { let a: [N + 1]u16 = .{ 0; N + 1 }; @sizeof([N - 1]u32) + a.len() }\n\
             enum Tree<T> { Leaf(T), Node(*Self, *Self) }\n\
             const A = pad.<3>(.{ 7, 0, 0, 0 });\nconst B = Twice.<2> { d: .{ 1; 4 } };\n\
             const C = [3]u8 { 0, 0, 0 }.name();\nconst V: Vec(u8) = Vec(u8) { data: 0 as *u8, len: 0 };\n\
             const D = V.name();\nconst E = small(5 as u16);\nconst F = pos.<4>();\nconst G = local.<3>();\n\
             const K = @sizeof(Tree.<u8>);"
        ),
        "const A: [9]u8 = .{ 7, 7, 7, 7, 7, 7, 7, 7, 7 }\nconst B: Twice.<2> = Twice.<2> { d: .{ 1, 1, 1, 1 } }\n\
         const C: u32 = 3\nconst V: Vec(u8) = Vec(u8) { data: 0x0 as *u8, len: 0 }\nconst D: u32 = 8\n\
         const E: usize = 2\nconst F: usize = 4\nconst G: usize = 12\nconst K: usize = 24\n"
    );
    // Each names the values the part used.
    assert_eq!(
        errors_with_notes(
            "fn f<const N: usize>(): [N - 1]u8 { .{ 0; N - 1 } }\nconst A = f.<0>();"
        ),
        [
            "attempt to compute `0 - 1`, which would overflow",
            "  `usize`'s range is `0..=18446744073709551615`",
            "  in `f`, with `N = 0`"
        ]
    );
    assert_eq!(
        errors_with_notes("struct S<const N: usize> { d: [10 / N]u8 }\nconst A = @sizeof(S.<0>);"),
        ["attempt to divide `10` by zero", "  in `S`, with `N = 0`"]
    );
    assert_eq!(
        errors_with_notes(
            "fn g<const N: usize>(): usize where N - 1 < 10 { N }\nconst A = g.<0>();"
        ),
        [
            "attempt to compute `0 - 1`, which would overflow",
            "  `usize`'s range is `0..=18446744073709551615`",
            "  in `g`, with `N = 0`"
        ]
    );
    // Reported once, where the call is checked; checking `h` meets it again, which walking
    // the HIR reports again.
    let (_, diags) = check("fn h(): [true + 1]u8 { .{} }\nconst A = h();");
    let msgs: Vec<_> = diags.iter().map(|d| d.msg.as_str()).collect();
    assert_eq!(msgs, ["mismatched types"]);
}

#[test]
fn const_blocks_keep_what_they_point_to() {
    // Only running MIR keeps it: walking the HIR drops what a `const` block points to with
    // the rest of the type checker's evaluation, and can't make a slice of `.{4, 5, 6}`.
    let (summary, diags) =
        check("fn slice(): u8 { let s: &[]u8 = const { &.{4, 5, 6} }; s[1] }\nconst D = slice();");
    assert!(diags.is_empty(), "{diags:?}");
    assert_eq!(summary, "const D: u8 = 5\n");
    let (_, diags) = check("fn f(): &u32 { const { let x: u32 = 1; &x } }\nconst X = f()->*;");
    let msgs: Vec<_> = diags.iter().map(|d| d.msg.as_str()).collect();
    assert_eq!(
        msgs,
        ["the value of a `const` block in `f` points to `x`, which no longer exists"]
    );
    let (_, diags) = check("fn f(): u32 { const { f() } }\nconst X = f();");
    let msgs: Vec<_> = diags.iter().map(|d| d.msg.as_str()).collect();
    assert_eq!(msgs, ["cycle detected when type-checking `f`"]);
}

/// What `?` needs, for `Res`, a `Result` of its own: the tests don't depend on how `core`
/// implements `Try` for its types. `E` is only in the trait `FromResidual<Res<!, E>>`, so
/// the impl is found by matching its trait as well as its type.
pub(crate) const TRY_PRELUDE: &str = "\
use core.ops.ControlFlow;
use core.ops.Try;
use core.ops.FromResidual;
use core.convert.From;
enum Res<T, E> { Ok(T), Err(E) }
impl<T, E> Res<T, E> { pub const Value: type = T; pub const Error: type = E; }
impl<T, E> Try for Res.<T, E> {
    const Output: type = T;
    const Residual: type = Res.<!, E>;
    fn from_output(output: T): Self { .Ok(output) }
    fn branch(self): ControlFlow.<Res.<!, E>, T> {
        match self { .Ok(v) => .Continue(v), .Err(e) => .Break(.Err(e)) }
    }
}
impl<T, E, F> FromResidual<Res<!, E>> for Res<T, F> where @includes(F, E) || @implements(F, From.<E>) {
    fn from_residual(r: Res<!, E>): Self {
        match r { .Err(e) => if @includes(F, E) { .Err(e) } else { .Err(F.from(e)) } }
    }
}
struct Code { n: u32 }
impl From<u8> for Code { fn from(v: u8): Code { Code { n: v as u32 + 100 } } }
fn half(x: u32): Res.<u32, u8> { if x % 2 == 0 { .Ok(x / 2) } else { .Err(x as u8) } }
";

#[test]
fn question_mark_widens_into_unions() {
    // An error goes into a union that includes it, and a union into a larger one; other
    // errors still convert with `From`.
    let src = format!(
        "{TRY_PRELUDE}\
enum IoError {{ Timeout, BadSector(u32) }}
enum ParseError {{ Eof, Bad(u8) }}
fn read(n: u32): Res<u32, IoError> {{ if n == 0 {{ .Err(.Timeout) }} else if n > 100 {{ .Err(.BadSector(n)) }} else {{ .Ok(n) }} }}
fn parse(n: u32): Res<u32, ParseError> {{ if n == 7 {{ .Err(.Bad(7)) }} else {{ .Ok(n * 2) }} }}
fn load(n: u32): Res<u32, IoError | ParseError> {{ .Ok(parse(read(n)?)?) }}
fn outer(n: u32): Res<u32, u8 | IoError | ParseError> {{
    let x = load(n)?;
    if x == 4 {{ return .Err(9); }}
    .Ok(x)
}}
fn same(n: u32): Res<u32, IoError> {{ .Ok(read(n)? + 1) }}
fn coded(x: u32): Res<u32, Code> {{ .Ok(half(x)?) }}
fn code(r: Res<u32, IoError | ParseError | u8>): u32 {{
    match r {{
        .Ok(v) => v,
        .Err(.Timeout) => 1000,
        .Err(.BadSector(n)) => 2000 + n,
        .Err(ParseError as p) => match p {{ .Eof => 3000, .Bad(b) => 4000 + b as u32 }},
        .Err(u8 as n) => 5000 + n as u32,
    }}
}}
const A = code(outer(5));
const B = code(outer(0));
const C = code(outer(200));
const D = code(outer(7));
const E = code(outer(2));
const F = match same(3) {{ .Ok(v) => v, .Err(_) => 0 }};
const G = match coded(3) {{ .Ok(v) => v, .Err(c) => c.n }};
const T = @typename(@return_type(outer));
"
    );
    assert_eq!(
        globals(&src),
        "const A: u32 = 10\nconst B: u32 = 1000\nconst C: u32 = 2200\nconst D: u32 = 4007\n\
         const E: u32 = 5009\nconst F: u32 = 4\nconst G: u32 = 103\n\
         const T: &str = \"Res.<u32, IoError | ParseError | u8>\"\n"
    );
}

#[test]
fn includes_and_return_type() {
    assert_eq!(
        globals(
            "enum IoError { Timeout }\nfn load(): u8 | IoError { 1 }\nfn id<T>(x: T): T { x }\n\
             fn parse(): bool | @return_type(load) { true }\n\
             const R = @return_type(parse);\nconst F = @return_type(fn(u8): bool);\nconst G = @return_type(id.<u16>);\n\
             const MEMBER = @includes(u8 | IoError, IoError);\nconst SAME = @includes(u8, u8);\n\
             const SMALLER = @includes(u8 | IoError | bool, IoError | u8);\n\
             const LARGER = @includes(IoError, u8 | IoError);\nconst OTHER = @includes(u8 | IoError, bool);"
        ),
        "const R: type = IoError | bool | u8\nconst F: type = bool\nconst G: type = u16\n\
         const MEMBER: bool = true\nconst SAME: bool = true\nconst SMALLER: bool = true\n\
         const LARGER: bool = false\nconst OTHER: bool = false\n"
    );
    assert_eq!(
        errors("fn id<T>(x: T): T { x }\nconst A = @return_type(id);\nconst B = @return_type(5);"),
        [
            "can't tell what `id` returns without its parameters",
            "`@return_type` takes a function, not `5`"
        ]
    );
}

#[test]
fn question_mark_while_compiling() {
    // `quarter(6)` stops at `half(3)`; `coded` turns its `u8` error into a `Code`.
    let src = format!(
        "{TRY_PRELUDE}\
fn quarter(x: u32): Res.<u32, u8> {{ let h = half(x)?; .Ok(half(h)?) }}
fn coded(x: u32): Res.<u32, Code> {{ .Ok(quarter(x)? + 1) }}
fn val(r: Res.<u32, Code>): u32 {{ match r {{ .Ok(v) => v, .Err(c) => c.n }} }}
const A = val(coded(12));
const B = val(coded(6));
const C = val(coded(5));
"
    );
    assert_eq!(
        globals(&src),
        "const A: u32 = 4\nconst B: u32 = 103\nconst C: u32 = 105\n"
    );
}

#[test]
fn allocation_intrinsics() {
    // The same intrinsics while compiling, on a local buffer.
    let src = "struct D { id: u32, next: *u32 }
impl Drop for D { fn drop(&mut self) { let p = self.next as *mut u32; p->* += self.id; } }
trait Show { fn id(&self): u32; }
impl Show for D { fn id(&self): u32 { self.id } }

fn run(): u32 {
    let mut count: u32 = 0;
    let mut slot: [2]u64 = .{ 0, 0 };
    let p = &mut slot as *mut [2]u64 as *mut D;
    @ptr_write(p, D { id: 1, next: &count });
    let d = @ptr_read(p);                  // moved out; dropped at the end of the block
    @ptr_write(p, D { id: 10, next: &count });
    let dp: *mut dyn Show = p;
    let n = @sizeof_val(dp) * 1000 + @alignof_val(dp) * 100;
    @drop_in_place(dp);                     // count += 10
    {
        let _d = d;                         // count += 1
    }
    let mut a: [8]u8 = .{ 0, 0, 0, 0, 0, 0, 0, 0 };
    let b: [4]u8 = .{ 1, 2, 3, 4 };
    let ap = &mut a as *mut u8;
    @memset(ap, 7, 8);
    @memcpy(ap, &b as *u8, 4);
    @memmove(ap.add(1), ap, 4);
    let mut sum: u32 = 0;
    let mut i: usize = 0;
    while i < 8 { sum = sum * 2 + a[i] as u32; i += 1; }
    count + n as u32 + sum * 100000
}
const R = run();";
    assert_eq!(globals(src), "const R: u32 = 38516811\n");
    assert_eq!(
        errors(
            "const BAD = {
    let mut a: [4]u8 = .{ 1, 2, 3, 4 };
    let p = &mut a as *mut u8;
    @memcpy(p.add(1), p, 2);
    a[0]
};"
        ),
        ["`@memcpy`'s source and destination overlap"]
    );
}

#[test]
fn generic_defaults() {
    // Parameters left out get their defaults, worked out with those before them: in types,
    // `Type.item`, unions, unit variants, and impls. A literal's are from typed fields, then
    // defaults, then untyped literals.
    let src = "\
struct Global {}
struct Arena { n: u32 }
trait Allocator { fn id(&self): u32; }
impl Allocator for Global { fn id(&self): u32 { 1 } }
impl Allocator for &Arena { fn id(&self): u32 { self.n } }
struct Vec<T, A = Global> { len: usize, alloc: A, x: *T }
impl<T> Vec<T> {
    fn new(): Self { Vec { len: 0, alloc: Global {}, x: 0 as *T } }
}
impl<T, A: Allocator> Vec<T, A> {
    fn with(alloc: A): Self { Vec { len: 0, alloc, x: 0 as *T } }
    fn id(&self): u32 { self.alloc.id() }
}
struct Pair<T, U = T> { a: T, b: U }
impl<T> Pair<T> { fn same(&self): bool { true } }
struct P<T> { a: T, b: T }
enum Opt<T = u8> { None, Some(T) }
const ARENA: Arena = Arena { n: 7 };
const A = @typename(Pair.<u16>);
const B = @typename(Opt);
const C = Vec.<u8>.new().id() + Vec.<u8, &Arena>.with(&ARENA).id() * 10;
const D = @typename(Vec.<u8> | u8);
const E: Opt<u16> = Opt.None;
const F = @typename(@typeof(Opt.None));
const G = Pair.<u8> { a: 1, b: 2 }.same();
const H = @typename(@typeof(Pair { a: 1 as u16, b: 2 }));
const I = @typename(@typeof(Pair { a: 1, b: 2 as u8 }));
const J = @typename(@typeof(P { a: 5 as u8, b: 5 }));
";
    assert_eq!(
        globals(src),
        "const ARENA: Arena = Arena { n: 7 }\nconst A: &str = \"Pair.<u16>\"\nconst B: &str = \"Opt\"\n\
         const C: u32 = 71\nconst D: &str = \"Vec.<u8> | u8\"\nconst E: Opt.<u16> = Opt.<u16>.None\n\
         const F: &str = \"Opt\"\nconst G: bool = true\nconst H: &str = \"Pair.<u16>\"\n\
         const I: &str = \"Pair.<i32, u8>\"\nconst J: &str = \"P.<u8>\"\n"
    );
    // An impl for the default doesn't apply to other values.
    let src = format!(
        "{}\nconst K = Pair.<u8, u16> {{ a: 1, b: 2 }}.same();\nconst L = Vec.<u8, &Arena>.new();",
        src.lines().take(16).collect::<Vec<_>>().join("\n")
    );
    assert_eq!(
        errors(&src),
        [
            "no method named `same` found for `Pair.<u8, u16>`",
            "no associated item named `new` found for `Vec.<u8, &Arena>`"
        ]
    );
}

#[test]
fn associated_calls_work_out_the_type() {
    // `W.with(x)`, its `<..>` parameters left out: from the arguments, as a generic
    // function's are, then the type wanted, then untyped literals and defaults.
    let src = "\
struct Global {}
struct Arena { n: u32 }
trait Allocator { fn id(&self): u32; }
impl Allocator for Global { fn id(&self): u32 { 1 } }
impl Allocator for &Arena { fn id(&self): u32 { self.n } }
struct Vec<T, A = Global> { len: usize, alloc: A, first: T }
impl<T> Vec<T> {
    fn new(first: T): Self { Vec { len: 1, alloc: Global {}, first } }
}
impl<T, A: Allocator> Vec<T, A> {
    fn with(first: T, alloc: A): Self { Vec { len: 1, alloc, first } }
    fn id(&self): u32 { self.alloc.id() }
}
struct W<T> { x: T }
impl<T> W<T> { fn with(x: T): Self { W { x } } fn get(self): T { self.x } }
struct S<T> { p: *T }
impl<T> S<T> { fn empty(): Self { S { p: 0 as *T } } }
struct Q<T> { x: T }
impl Q<u8> { fn make(): Self { Q { x: 1 } } }
impl Q<u16> { fn make(): Self { Q { x: 2 } } }
const ARENA: Arena = Arena { n: 7 };
";
    let ok = format!(
        "{src}\
const A = W.with(5 as u8).x;
const B = @typename(@typeof(W.with(5)));
const C: W<u16> = W.with(5);
const D = @typename(@typeof(Vec.new(3 as u16)));
const E = @typename(@typeof(Vec.with(3 as u16, &ARENA)));
const F = Vec.with(3, &ARENA).id();
const G = @typename(@typeof(Vec.<u8>.new(3)));
const H = W.get(W.with(true));
const I: S<u8> = S.empty();
"
    );
    assert_eq!(
        globals(&ok),
        "const ARENA: Arena = Arena { n: 7 }\nconst A: u8 = 5\nconst B: &str = \"W.<i32>\"\n\
         const C: W.<u16> = W.<u16> { x: 5 }\nconst D: &str = \"Vec.<u16>\"\n\
         const E: &str = \"Vec.<u16, &Arena>\"\nconst F: u32 = 7\nconst G: &str = \"Vec.<u8>\"\n\
         const H: bool = true\nconst I: S.<u8> = S.<u8> { p: 0x0 as *u8 }\n"
    );
    let bad =
        format!("{src}const L = S.empty();\nconst M = Vec.with(1 as u8);\nconst N = Q.make();\n");
    assert_eq!(
        errors(&bad),
        [
            "can't work out `T` for `S`",
            "no impl of `Vec` has a `with` that takes `(u8)`",
            "can't tell which `Q` this `make` is for",
        ]
    );
}

#[test]
fn drop_applies_to_every_instance() {
    // A `Drop` impl for some instances of a type would leave the rest leaking. It needs no
    // bounds: `drop` is checked for each type it's used with.
    let src = "\
trait Allocator { fn id(&self): u32; }
struct Global {}
impl Allocator for Global { fn id(&self): u32 { 1 } }
struct Box<T, A = Global> { x: T, alloc: A }
impl<T, A: Allocator> Drop for Box<T, A> { fn drop(&mut self) {} }
struct W<T> { x: T }
impl Drop for W<u8> { fn drop(&mut self) {} }
struct V<T, U> { x: T, y: U }
impl<T> Drop for V<T, T> { fn drop(&mut self) {} }
struct P<T, A = Global> { x: T, a: A }
impl<T> Drop for P<T> { fn drop(&mut self) {} }
struct Ok1<T, A = Global> { x: T, a: A }
impl<T, A> Drop for Ok1<T, A> { fn drop(&mut self) { let _ = self.a.id(); } }
const X = { let _o = Ok1 { x: 1 as u8, a: Global {} }; 1 as u32 };
";
    assert_eq!(
        errors(src),
        [
            "`Drop` must apply to every `Box`",
            "`Drop` must apply to every `W`",
            "`Drop` must apply to every `V`",
            "`Drop` must apply to every `P`"
        ]
    );
}

#[test]
fn untyped_blocks() {
    // A block whose value is untyped is built as code, not evaluated as a constant on its
    // own (which built it again, a cycle), and its value stays untyped.
    assert_eq!(
        globals("const K = { 5 };\nconst J = { let a = 2; a * 10 };\nconst A: u8 = K + J;\n"),
        "const K: {integer} = 5\nconst J: {integer} = 20\nconst A: u8 = 25\n"
    );
}

#[test]
fn unit_structs() {
    // `struct S;` has no fields. `S` is the type, but where an `S` (or a union with it) is
    // wanted, it's the value; a generic one takes its `<..>` parameters from what's wanted.
    assert_eq!(
        globals(
            "struct A;\nstruct B {}\nstruct M<_T>;\n\
             const X: A = A;\nconst Y: A | B = B;\nconst T = A;\nconst Z: M.<u8> = M;\n"
        ),
        "const X: A = A {}\nconst Y: A | B = B {}\nconst T: type = A\nconst Z: M.<u8> = M.<u8> {}\n"
    );
    assert_eq!(
        errors_with_notes("struct A;\nfn f(): u8 { A }"),
        [
            "mismatched types",
            "  `A` has no fields, so it stands for its value, but only where that type (or a union with it) is wanted"
        ]
    );
}

#[test]
fn impls_that_never_apply() {
    // An impl's parameters are found by matching, which can't go through a call or
    // arithmetic: such an impl would never apply, so it's an error.
    assert_eq!(
        errors(
            "fn F(T: type): type { struct { inner: T } }\n\
             trait Get { fn get(&self): u8; }\n\
             impl<T> Get for F(T) { fn get(&self): u8 { 1 } }\n\
             impl<const N: usize> Get for [N + 1]u8 { fn get(&self): u8 { 2 } }\n\
             impl<T> Get for *[]T { fn get(&self): u8 { 3 } }\n"
        ),
        ["this impl would never apply", "this impl would never apply"]
    );
}

#[test]
fn aliases() {
    // Each use is the type the alias stands for, with what's left out given its default.
    assert_eq!(
        globals(
            "struct IoError;\nconst Result<T, E = IoError> = core.result.Result<T, E>;\n\
             const A = @typename(Result.<u8>);\nconst B = @typename(Result.<u8, u16>);\n\
             const P<T = u8> = *T;\nconst C = @typename(P);\n"
        ),
        "const A: &str = \"core.result.Result.<u8, IoError>\"\n\
         const B: &str = \"core.result.Result.<u8, u16>\"\nconst C: &str = \"*u8\"\n"
    );
    // What it stands for must be made of what matching goes through.
    assert_eq!(
        errors_with_notes("const Foo<T> = struct { inner: T };"),
        [
            "`Foo` can't be an alias for this",
            "  an alias stands for a type made only of `<..>`, pointers, references, arrays, slices, tuples and `@unsigned_int(N)`, so that its parameters can be found from a type, as a generic struct's are",
            "  for a generic struct, put the parameters on it: `const Foo = struct<..> { .. };`",
        ]
    );
    assert_eq!(
        errors(
            "fn Vec(T: type): type { struct { p: *T } }\nconst V<T> = Vec(T);\nconst A<const N: usize> = [N + 1]u8;"
        ),
        [
            "`V` can't be an alias for this",
            "`A` can't be an alias for this"
        ]
    );
    assert_eq!(
        errors(
            "const R<T, E> = core.result.Result<T, E>;\nconst X: R<u8> = .Ok(1);\nconst Y: R<u8, u8, u8> = .Ok(1);"
        ),
        [
            "missing 1 `<..>` parameter for `R`",
            "`R` takes 2 `<..>` parameters but 3 were given"
        ]
    );
}

#[test]
fn untyped_constants_stay_exact() {
    // Untyped operands stay untyped, as in Go: worked out exactly, and only the result
    // takes the type wanted. An untyped `if` or `match` worked out while compiling stays
    // untyped too.
    assert_eq!(
        globals(
            "const HUGE = 1 << 100;\nconst A: u8 = HUGE >> 98;\nconst K = if true { 1 } else { 0 };\n\
             const KA: u8 = K;\nconst M = match 3 { 3 => 300, _ => 0 };\nconst MA: u16 = M;\n\
             const F = if false { 1 } else { 2.5 };\nconst FF: f32 = F;\n"
        ),
        "const HUGE: {integer} = 1267650600228229401496703205376\nconst A: u8 = 4\n\
         const K: {integer} = 1\nconst KA: u8 = 1\nconst M: {integer} = 300\nconst MA: u16 = 300\n\
         const F: {float} = 2.5\nconst FF: f32 = 2.5\n"
    );
}

#[test]
fn integer_widths() {
    assert_eq!(
        errors("const A: @unsigned_int(5) = 31;\nconst B: @signed_int(3) = -4;"),
        Vec::<String>::new()
    );
    assert_eq!(
        errors("const A: @unsigned_int(0) = 1;\nconst B: @signed_int(true) = 1;"),
        [
            "there's no 0-bit integer type",
            "`@signed_int` takes a width, not `true`"
        ]
    );
}

#[test]
fn volatile_access_only_at_run_time() {
    assert_eq!(
        errors("const C: u32 = { let x: u32 = 1; @volatile_read(&x as *u32) };"),
        ["`@volatile_read` can't run while compiling"]
    );
}
