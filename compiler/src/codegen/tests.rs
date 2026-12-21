//! Programs compiled to executables and run. Skipped where there's no `clang`.

use std::{
    path::Path,
    process::Command,
    sync::atomic::{AtomicU32, Ordering},
};

use crate::{
    diagnostics::{DiagCtxt, Level},
    hir,
    package::Loader,
    source_map::SourceMap,
    tcx::{Target, TyCtxt},
};

/// The LLVM IR of `src`, with a C `main` if `entry`; or the messages of its errors.
fn ir(src: &str, entry: bool) -> Result<String, Vec<String>> {
    ir_for(src, entry, Target::host())
}

/// Like [`ir`], for `target`.
fn ir_for(src: &str, entry: bool, target: Target) -> Result<String, Vec<String>> {
    let dcx = DiagCtxt::new();
    let mut source_map = SourceMap::new();
    let mut read = |path: &Path| match path.to_str() {
        Some("test.oc") => Ok(src.to_string()),
        _ => crate::package::read_file(path),
    };
    let mut loader = Loader::new(&mut source_map, &dcx, &mut read);
    let program = loader
        .load_program(Path::new("test.oc"), &crate::default_sysroot_path())
        .unwrap();
    let hir = hir::lower(&program.root, &program.deps(), &program.imports, &dcx);
    assert!(
        !dcx.has_errors(),
        "{src:?} failed to lower: {:#?}",
        dcx.take()
    );
    let mut tcx = TyCtxt::new(&hir, &dcx);
    tcx.target = target;
    tcx.check_file();
    assert!(
        !dcx.has_errors(),
        "{src:?} failed to check: {:#?}",
        dcx.take()
    );
    let ir = super::emit(&tcx, entry);
    let errors: Vec<String> = dcx
        .take()
        .into_iter()
        .filter(|d| d.level == Level::Error)
        .map(|d| d.msg)
        .collect();
    match ir {
        Ok(ir) if errors.is_empty() => Ok(ir),
        _ => Err(errors),
    }
}

fn have_clang() -> bool {
    Command::new("clang")
        .arg("--version")
        .output()
        .is_ok_and(|o| o.status.success())
}

/// How a program ended, and what it printed.
#[derive(Debug, PartialEq)]
enum Exit {
    Code(i32, String),
    /// Killed by a signal, as by a trap.
    Signal,
}

/// Compiles and runs `src`. `None` without `clang`.
fn run(src: &str) -> Option<Exit> {
    static N: AtomicU32 = AtomicU32::new(0);
    if !have_clang() {
        eprintln!("skipped: no `clang`");
        return None;
    }
    let ir =
        ir(src, true).unwrap_or_else(|errors| panic!("{src:?} failed to compile: {errors:#?}"));
    let exe = std::env::temp_dir().join(format!(
        "ochre-test-{}-{}",
        std::process::id(),
        N.fetch_add(1, Ordering::Relaxed)
    ));
    let options = super::LinkOptions {
        target: Target::host(),
        object: false,
        args: &[],
    };
    super::link(&ir, &exe, &options).unwrap_or_else(|msg| panic!("{msg}\n{ir}"));
    let output = Command::new(&exe).output().expect("the program runs");
    let _ = std::fs::remove_file(&exe);
    let stdout = String::from_utf8(output.stdout).expect("the output is UTF-8");
    Some(match output.status.code() {
        Some(code) => Exit::Code(code, stdout),
        None => Exit::Signal,
    })
}

/// The exit code of `src`, which must print nothing and not trap.
fn exit_code(src: &str) -> Option<i32> {
    run(src).map(|exit| match exit {
        Exit::Code(code, out) if out.is_empty() => code,
        other => panic!("{src:?} ended with {other:?}"),
    })
}

#[test]
fn arithmetic_and_calls() {
    let Some(code) = exit_code(
        "fn fib(n: u32): u32 { if n < 2 { n } else { fib(n - 1) + fib(n - 2) } }
         fn main(): i32 { fib(10) as i32 }",
    ) else {
        return;
    };
    assert_eq!(code, 55);

    let src = "fn main(): u8 {
                   let mut sum: u64 = 0;
                   let mut i: u64 = 1;
                   while i <= 100 { sum += i * i; i += 1; }
                   // 338350, and shifts, odd widths, signed division, and bitwise operators.
                   let odd: u24 = 0xffffff;
                   let s: i16 = -7;
                   let bits = (odd >> 20) as u64 ^ 1 | (1 << 3);
                   ((sum % 256) as i64 + (s / 2) as i64 + bits as i64) as u8
               }";
    // 338350 % 256 = 174; -7 / 2 = -3; (15 ^ 1) | 8 = 14.
    assert_eq!(exit_code(src), Some(174 - 3 + 14));
}

#[test]
fn main_without_a_result_exits_with_zero() {
    assert_eq!(
        exit_code("fn main() { let x = 1 + 1; }"),
        have_clang().then_some(0)
    );
}

#[test]
fn floats_and_casts() {
    let src = "fn half(x: f64): f64 { x / 2.0 }
               fn main(): i32 {
                   let f: f32 = 2.75;
                   let big: f64 = 1e300;
                   let a = (half(f as f64 * 4.0)) as i32;    // 5
                   let b = (big as u8) as i32;               // saturates at 255
                   let c = (-1.5 as i8) as i32;              // -1
                   let d = if f > 2.5 && -f < 0.0 { 100 } else { 0 };
                   a + b + c + d - 300
               }";
    assert_eq!(
        exit_code(src),
        have_clang().then_some(5 + 255 - 1 + 100 - 300)
    );
}

#[test]
fn pointers_tuples_and_structs() {
    let src = "struct P { a: u8, b: u32, c: u16 }
               fn sum(p: P): u32 { p.a as u32 + p.b + p.c as u32 }
               fn make(a: u8): P { P { a, b: 20, c: 300 } }
               fn bump(x: &mut i32) { *x += 1; }
               fn main(): i32 {
                   let mut x: i32 = 1;
                   bump(&mut x);
                   let p = &mut x;
                   *p *= 10;
                   let t = (x, true, 'a');
                   let arr: [3]i32 = .{ 1, 2, 3 };
                   let mut i: usize = 0;
                   let mut total = 0;
                   while i < 3 { total += arr[i]; i += 1; }
                   let q = make(5);
                   (sum(q) as i32 - 300) + t.0 + total + if t.1 { t.2 as i32 } else { 0 }
               }";
    // 25 + 20 + 6 + 97
    assert_eq!(
        exit_code(src),
        have_clang().then_some(25 + 20 + 6 + 97 - 300 + 300)
    );
}

#[test]
fn strings_and_extern_functions() {
    let src = r#"extern "C" { fn putchar(c: i32): i32; }
               fn print(s: &[]u8) {
                   let mut i: usize = 0;
                   while i < s.len() { putchar(s[i] as i32); i += 1; }
               }
               fn main(): i32 {
                   let hi: [3]u8 = .{ 104, 105, 10 };
                   print(&hi);
                   "hello".len() as i32
               }"#;
    let Some(exit) = run(src) else { return };
    assert_eq!(exit, Exit::Code(5, "hi\n".to_string()));
}

#[test]
fn function_pointers() {
    // A function becomes a pointer to it where one is wanted: in a variable, a field, an
    // array, an argument. An `extern "C"` one is called with the C ABI.
    let src = r#"extern "C" { fn putchar(c: i32): i32; }
               fn one(): i32 { 1 }
               fn two(): i32 { 2 }
               fn inc(x: i32): i32 { x + 1 }
               fn apply(f: fn(i32): i32, x: i32): i32 { f(x) }
               struct Ops { pick: fn(): i32 }
               fn main(): i32 {
                   let mut f: fn(): i32 = one;
                   let a = f();
                   f = two;
                   let b = f();
                   let ops = Ops { pick: two };
                   let c = (ops.pick)();
                   let table: [2]fn(): i32 = .{ one, two };
                   let d = table[1]();
                   let out: extern "C" fn(i32): i32 = putchar;
                   out(79); out(75); out(10);
                   let g = one;
                   let e = g() + apply(inc, 3);
                   if f as usize != 0 { a * 100 + b * 10 + c + d + e } else { 0 }
               }"#;
    let Some(exit) = run(src) else { return };
    assert_eq!(exit, Exit::Code(129, "OK\n".to_string()));
}

#[test]
fn enums() {
    // Variants built at run time and as constants, passed, returned, and matched; a
    // fieldless enum cast to its discriminant.
    let src = r#"extern "C" { fn putchar(c: i32): i32; }
               enum Shape { Circle(u32), Rect { w: u32, h: u32 }, Empty }
               impl Copy for Shape {}
               enum Color: i8 { Red = -1, Green = 5, Blue }
               impl Copy for Color {}
               enum Msg { Text(&[]u8), Code(u16, Color) }
               fn area(s: Shape): u32 {
                   match s {
                       .Circle(r) => 3 * r * r,
                       .Rect { w, h } => w * h,
                       .Empty => 0,
                   }
               }
               fn find(xs: &[]u8, x: u8): Option<usize> {
                   let mut i: usize = 0;
                   while i < xs.len() { if xs[i] == x { return .Some(i); } i += 1; }
                   .None
               }
               fn print(m: &Msg): i32 {
                   match m {
                       .Text(b) => { let mut i: usize = 0; while i < b.len() { putchar(b[i] as i32); i += 1; } 0 }
                       .Code(n, c) => *n as i32 + *c as i32,
                   }
               }
               fn main(): i32 {
                   let shapes: [3]Shape = .{ .Rect { w: 2, h: 3 }, .Empty, .Circle(1) };
                   let mut a: u32 = 0;
                   let mut i: usize = 0;
                   while i < 3 { a += area(shapes[i]); i += 1; }
                   let xs: [4]u8 = .{ 7, 8, 9, 10 };
                   let found = match find(&xs, 9) { .Some(i) => i as i32, .None => 100 };
                   let missing = find(&xs, 1) is .None;
                   // Made while compiling: a constant holding a pointer.
                   let hello: Msg = const { Msg.Text(b"O") };
                   print(&hello);
                   print(&Msg.Text(b"K\n"));
                   let code = print(&Msg.Code(10, .Blue));
                   if missing && Color.Red as i32 == -1 && Color.Red as u8 == 255 {
                       a as i32 * 100 + found * 10 + code
                   } else { 0 }
               }"#;
    let Some(exit) = run(src) else { return };
    // 9 * 100 + 2 * 10 + (10 + 6)
    assert_eq!(exit, Exit::Code(936 % 256, "OK\n".to_string()));
}

#[test]
fn constants_in_memory() {
    // Values made while compiling, with the pointers in them. `len` is also the name of
    // core's slice method; the two get different symbols.
    let src = r#"enum Msg { Text(&[]u8), Code(u16) }
               struct P { a: u8, b: u32, name: &str }
               fn len(m: &Msg): usize { match m { .Text(b) => b.len(), .Code(_) => 0 } }
               fn main(): usize {
                   let hello: Msg = const { Msg.Text(b"O") };
                   let p: P = const { P { a: 1, b: 2, name: "hi" } };
                   let q = const { (1 as u8, 2 as u64) };
                   len(&hello) + p.name.len() + q.1 as usize + p.a as usize
               }"#;
    assert_eq!(exit_code(src), have_clang().then_some(6));
    let ir = ir(src, false).unwrap();
    // No tag: `Text`'s pointer is never null, and `Code` would be.
    assert!(
        ir.contains(r#"constant <{ ptr, [8 x i8] }> <{ ptr @alloc."#),
        "{ir}"
    );
}

#[test]
fn globals() {
    // `static mut`s are written at run time, through pointers too; the other statics are
    // read-only. Their values, and what those point to, were worked out while compiling.
    let src = r#"extern "C" { fn puts(s: *u8): i32; }
               static LIMIT: u32 = 10;
               static mut COUNT: u32 = 0;
               static NAMES: [3]&str = .{ "a", "bb", "ccc" };
               static mut TABLE: [4]u16 = .{ 1, 2, 3, 4 };
               static GREETING: *u8 = c"OK";
               struct Cfg { name: &str, flags: u8 }
               static CFG: Cfg = Cfg { name: "cfg", flags: 3 };
               static mut CUR: &Cfg = &CFG;
               static mut BUF: &mut [4]u8 = &mut .{ 1, 2, 3, 4 };
               fn one(): u32 { 1 }
               fn two(): u32 { 2 }
               static mut OP: fn(): u32 = one;
               fn bump(): u32 { COUNT += 1; COUNT }
               fn main(): u32 {
                   while bump() < LIMIT {}
                   TABLE[2] = 30;
                   let p = &mut TABLE;
                   p[0] += 5;
                   BUF[1] = 20;
                   let a = OP();
                   OP = two;
                   puts(GREETING);
                   COUNT + NAMES[2].len() as u32 + TABLE[0] as u32 + TABLE[2] as u32
                       + CUR.flags as u32 + CUR.name.len() as u32 + BUF[1] as u32 + a + OP()
               }"#;
    let Some(exit) = run(src) else { return };
    // 10 + 3 + 6 + 30 + 3 + 3 + 20 + 1 + 2
    assert_eq!(exit, Exit::Code(78, "OK\n".to_string()));
    let ir = ir(src, false).unwrap();
    for line in [
        r#"@"ochre:COUNT" = internal global <{ [4 x i8] }> <{ [4 x i8] zeroinitializer }>, align 4"#,
        r#"@"ochre:LIMIT" = internal constant"#,
        r#"@"ochre:CUR" = internal global <{ ptr }> <{ ptr @"ochre:CFG" }>, align 8"#,
        r#"@"ochre:OP" = internal global <{ ptr }> <{ ptr @"ochre:one" }>, align 8"#,
    ] {
        assert!(ir.contains(line), "{line}\n{ir}");
    }
    // What a `static mut` points to can be written too.
    assert!(
        ir.contains(r#"private global <{ [4 x i8] }> <{ [4 x i8] c"\01\02\03\04" }>"#),
        "{ir}"
    );
}

/// `==` on every kind of value, each check a bit of the result: all of them, 32767, if
/// every one holds. The compile-time tests run it too.
pub(crate) const EQUALITY: &str = r#"
    struct P { x: u8, y: f32, name: &str }
    enum E { A(u8, &str), B, C { v: [2]u16 } }
    struct Node { v: u8, next: *Node }
    struct List { v: u8, rest: Option<&List> }
    fn check(c: bool, bit: u32): u32 { if c { bit } else { 0 } }
    fn equality(): u32 {
        let s: &str = "hello";
        let xs: [3]u8 = .{ 1, 2, 3 };
        let ys: [3]u8 = .{ 1, 2, 3 };
        let zs: [2]u8 = .{ 1, 2 };
        let a: &[]u8 = &xs;
        let b: &[]u8 = &ys;
        let short: &[]u8 = &zs;
        let pa = P { x: 1, y: 0.5, name: "p" };
        let pb = P { x: 1, y: 0.5, name: "p" };
        let nan = P { x: 1, y: 0.0 as f32 / 0.0, name: "p" };
        let x: u8 = 5;
        let y: u8 = 5;
        let l2 = List { v: 2, rest: .None };
        let l1 = List { v: 1, rest: .Some(&l2) };
        let m2 = List { v: 2, rest: .None };
        let m1 = List { v: 1, rest: .Some(&m2) };
        let n = Node { v: 1, next: 0 as *Node };
        check(s == "hello", 1) + check(s != "hellO", 2) + check(a == b, 4) + check(pa == pb, 8)
            + check(nan != nan, 16) + check(&x == &y, 32) + check(E.A(1, "z") == E.A(1, "z"), 64)
            + check(E.B != E.C { v: .{ 1, 2 } }, 128)
            + check(E.C { v: .{ 1, 2 } } == E.C { v: .{ 1, 2 } }, 256)
            + check(l1 == m1, 512) + check((1, "a") != (1, "b"), 1024) + check(xs == ys, 2048)
            + check(n == n, 4096) + check(a as *[]u8 != b as *[]u8, 8192) + check(short != b, 16384)
    }"#;

/// Enums told apart by values their data never holds, each check a bit of the result: all
/// of them, 2047, if every one holds. The compile-time tests run it too.
pub(crate) const NICHES: &str = r#"
    enum Mid { X, Y(char), Z }
    impl Copy for Mid {}
    enum Three { A(bool), B, C }
    impl Copy for Three {}
    enum Gap { P = 3, Q(bool) = 7, R = 9 }
    enum Tagged: u8 { A(&u8), B }
    enum Color { R, G, B }
    struct Counted { r: &u8, drops: *mut u32 }
    impl Drop for Counted { fn drop(&mut self) { let n = self.drops; n->* += 1; } }
    fn check(c: bool, bit: u32): u32 { if c { bit } else { 0 } }
    fn one(): u8 { 1 }
    fn gap(g: Gap): u8 { match g { .P => 1, .Q(b) => if b { 2 } else { 3 }, .R => 4 } }
    // `Code`'s field goes after `Text`'s pointer, whose null says it's a `Code`.
    enum Msg { Text(&[]u8), Code(u16) }
    fn code(n: u16): Msg { .Code(n) }
    fn msg(m: Msg): u16 { match m { .Text(t) => t.len() as u16, .Code(n) => n } }
    fn count(x: &u8): u32 {
        let mut drops: u32 = 0;
        {
            let _a: Option<Counted> = .Some(Counted { r: x, drops: &mut drops });
            let _b: Option<Counted> = .None;
        }
        drops
    }
    fn niches(): u32 {
        let x: u8 = 5;
        let some: Option<&u8> = .Some(&x);
        let none: Option<&u8> = .None;
        let f: Option<fn(): u8> = .Some(one);
        let ob: Option<Option<bool>> = .Some(.None);
        let oc: Option<char> = .Some('z');
        let mids: [3]Mid = .{ .X, .Y('q'), .Z };
        let three: [3]Three = .{ .A(true), .B, .C };
        check(match some { .Some(r) => *r == 5, .None => false }, 1)
            + check(none is .None && some != none, 2)
            + check(match f { .Some(g) => g() == 1, .None => false }, 4)
            + check(match ob { .Some(.None) => true, _ => false } && ob != .None && ob != .Some(.Some(false)), 8)
            + check(oc == .Some('z') && oc != .None, 16)
            + check(mids[0] is .X && mids[2] is .Z && match mids[1] { .Y(c) => c == 'q', _ => false }, 32)
            + check(three[0] == .A(true) && three[1] is .B && three[2] is .C && three[1] != three[2], 64)
            + check(gap(.P) == 1 && gap(.Q(false)) == 3 && gap(.R) == 4 && gap(.Q(true)) == 2, 128)
            + check(count(&x) == 1, 256)
            + check(@sizeof(Option.<&u8>) == 8 && @sizeof(Option.<fn(): u8>) == 8 && @sizeof(Option.<&[]u8>) == 16
                && @sizeof(Option.<Option.<bool>>) == 1 && @sizeof(Option.<char>) == 4 && @sizeof(Mid) == 4
                && @sizeof(Three) == 1 && @sizeof(Gap) == 1 && @sizeof(Tagged) == 16
                && @sizeof(Option.<Color>) == 1 && @sizeof(Option.<u32>) == 8 && @sizeof(Msg) == 16, 512)
            + check(msg(code(x as u16 + 400)) == 405 && msg(.Text(b"abc")) == 3, 1024)
    }"#;

#[test]
fn niches() {
    // The exit code is which checks failed.
    let src = format!("{NICHES}\nfn main(): u32 {{ (2047 - niches()) % 255 }}");
    assert_eq!(exit_code(&src), have_clang().then_some(0));
    // `Option<&T>` is a pointer, `None` being null.
    let ir = ir("fn main(): bool { let x: u8 = 1; let o: Option<&u8> = .None; let p: Option<&u8> = .Some(&x); o != p }", false).unwrap();
    assert!(
        ir.contains("constant [8 x i8] zeroinitializer, align 8"),
        "{ir}"
    );
}

/// Pattern types, `T is P`, and their niches: shared with the evaluator's tests, which run
/// the same checks while compiling.
pub(crate) const PATTERNS: &str = r#"
    // Never `u32::MAX`, so an `Option<Id>` is 4 bytes, `None` being `0xFFFF_FFFF`.
    struct Id(u32 is ..=0xFFFF_FFFE);
    impl Copy for Id {}
    enum Small { A(i8 is -10..=10), B, C }
    impl Copy for Small {}
    const Lower: type = char is 'a'..='z' | '_';
    fn check(c: bool, bit: u32): u32 { if c { bit } else { 0 } }
    fn sign(x: i8 is -10..=10): u32 { match x { -10..=-1 => 1, 0 => 2, 1..=10 => 3 } }
    fn widen(x: u8 is 3..=4): u8 is 1..=9 { x }
    fn lower(c: char): Option<Lower> { if c >= 'a' && c <= 'z' { .Some(c as Lower) } else { .None } }
    fn id(n: u32): Option<Id> { if n == 0xFFFF_FFFF { .None } else { .Some(Id(n as (u32 is ..=0xFFFF_FFFE))) } }
    fn small(s: Small): i32 { match s { .A(v) => v as i32, .B => 20, .C => 30 } }
    fn read(r: &u8): u8 { *r }
    fn patterns(): u32 {
        let none: Option<Id> = .None;
        let bits = (&none as *Option.<Id> as *u32)->*;
        let big = match id(0xFFFF_FFFE) { .Some(i) => i.0 as u64 + 1, .None => 0 };
        let smalls: [3]Small = .{ .A(-10), .B, .C };
        let w: u8 is 1..=9 = widen(4);
        let first: u8 = w;
        check(@sizeof(Option.<Id>) == 4 && bits == 0xFFFF_FFFF && id(0xFFFF_FFFF) is .None, 1)
            + check(big == 0xFFFF_FFFF, 2)
            + check(sign(-3) == 1 && sign(0) == 2 && sign(10) == 3, 4)
            + check(small(smalls[0]) == -10 && small(smalls[1]) == 20 && small(smalls[2]) == 30, 8)
            + check(match lower('q') { .Some(c) => c == 'q', .None => false } && lower('Q') is .None, 16)
            + check(first + 1 == 5 && read(&w) == 4, 32)
            + check(@sizeof(Small) == 1 && @sizeof(Option.<Lower>) == 4 && @sizeof(Option.<u8 is ..=254>) == 1
                && @sizeof(Option.<u24 is ..=5>) == 8 && @sizeof(Option.<i16 is -5..=5 | 100>) == 2, 64)
    }"#;

#[test]
fn pattern_types() {
    // The exit code is which checks failed.
    let src = format!("{PATTERNS}\nfn main(): u32 {{ (127 - patterns()) % 255 }}");
    assert_eq!(exit_code(&src), have_clang().then_some(0));
    // A cast into one is checked as the code runs.
    let src = "fn check(n: u32): u32 is ..=0xFFFF_FFFE { n as (u32 is ..=0xFFFF_FFFE) }
               fn main(): i32 { let n: u32 = 0xFFFF_FFFF; check(n) as i32 }";
    assert_eq!(run(src), have_clang().then_some(Exit::Signal));
    let src = "fn check(n: u32): u32 is ..=0xFFFF_FFFE { n as (u32 is ..=0xFFFF_FFFE) }
               fn main(): u32 { check(7) }";
    assert_eq!(exit_code(src), have_clang().then_some(7));
}

/// Default methods: one calling the impl's method, a supertrait's, and another default
/// through `Self`; one overridden; called on a value, through a bound, and through the
/// trait. `defaults()` is 11.
pub(crate) const DEFAULTS: &str = r#"
    trait Base { fn b(&self): i32; }
    trait Show: Base {
        fn show(&self): i32;
        fn twice(&self): i32 { self.show() * 2 }
        fn plus(&self): i32 { self.twice() + self.b() + Self.k() }
        fn k(): i32 { @sizeof(Self) as i32 }
    }
    struct A { x: i32 }
    impl Base for A { fn b(&self): i32 { 100 } }
    impl Show for A { fn show(&self): i32 { self.x } }
    struct B {}
    impl Base for B { fn b(&self): i32 { 0 } }
    impl Show for B { fn show(&self): i32 { 1 } fn twice(&self): i32 { 7 } }
    fn get<T: Show>(t: &T): i32 { t.plus() }
    fn defaults(): i32 {
        let a = A { x: 5 };
        let b = B {};
        // 114 - 110 + 7 + (7 + 0 + 0) - 7
        a.plus() - 110 + Show.twice(&b) + get(&b) - 7
    }"#;

/// Generic traits: impls for two parameters picked by the arguments' types, through the
/// type, a method, the trait without its parameters, and with them; a generic impl; a
/// default and an associated constant using the parameter; a bound. `generic_traits()` is
/// 81.
pub(crate) const GENERIC_TRAITS: &str = r#"
    trait Conv<T> {
        fn conv(t: T): Self;
        fn get(&self, t: T): i32;
        fn twice(t: T): Self { Self.conv(t) }
        const SIZE: usize = @sizeof(T);
    }
    struct A { x: i32 }
    impl Conv<u8> for A { fn conv(_t: u8): A { A { x: 1 } } fn get(&self, _t: u8): i32 { 10 } }
    impl Conv<u16> for A { fn conv(_t: u16): A { A { x: 2 } } fn get(&self, _t: u16): i32 { 20 } }
    struct W<X> { x: X }
    impl<X> Conv<X> for W<X> { fn conv(t: X): W<X> { W { x: t } } fn get(&self, _t: X): i32 { 0 } }
    fn make<S: Conv<u8>>(): S { S.conv(5) }
    fn generic_traits(): i32 {
        let a = A.conv(3 as u16);
        let b: A = Conv.conv(3 as u8);
        let c: A = Conv.<u8>.conv(3);
        let w = W.<u16>.conv(30);
        let m: W<u8> = make();
        // 2 + 3 + 10 + 20 + 30 + 5 + 1 + 2 + 8
        a.x + b.x * 3 + a.get(1 as u8) + c.get(1 as u16) + w.x as i32 + m.x as i32
            + A.twice(4 as u8).x + A.twice(4 as u16).x + W.<u64>.SIZE as i32
    }"#;

#[test]
fn generic_traits() {
    let src = format!("{GENERIC_TRAITS}\nfn main(): i32 {{ generic_traits() }}");
    assert_eq!(exit_code(&src), have_clang().then_some(81));
}

/// Operators on structs, through `core.ops`: `+`, `+=`, unary `-` and `!`, and `*` by two
/// impls picked by the right-hand side's type; `T.Output` under a bound, for a struct
/// and a builtin type; a trait parameter's default, and `Self.Out` in a trait meaning its
/// own; a struct parameter's default. `operators()` is 35.
pub(crate) const OPERATORS: &str = r#"
    use core.ops.{Add, AddAssign, Mul, Neg, Not};
    struct V { x: i32, y: i32 }
    impl Copy for V {}
    impl Add for V { const Output = V; fn add(self, rhs: V): V { V { x: self.x + rhs.x, y: self.y + rhs.y } } }
    impl Mul<i32> for V { const Output = V; fn mul(self, k: i32): V { V { x: self.x * k, y: self.y * k } } }
    impl Mul for V { const Output = i32; fn mul(self, o: V): i32 { self.x * o.x + self.y * o.y } }
    impl Neg for V { const Output = V; fn neg(self): V { V { x: -self.x, y: -self.y } } }
    impl AddAssign for V { fn add_assign(&mut self, rhs: V) { self.x += rhs.x; self.y += rhs.y; } }
    struct Flag { on: bool }
    impl Not for Flag { const Output = bool; fn not(self): bool { !self.on } }
    trait Scale<K = Self> { const Out: type; fn scale(self, k: K): Self.Out; }
    impl Scale for V { const Out = V; fn scale(self, k: V): V { V { x: self.x * k.x, y: self.y * k.y } } }
    impl Scale<i32> for V { const Out = i32; fn scale(self, k: i32): i32 { self.x * k } }
    struct Cell<T = i32> { v: T }
    fn sum<T>(a: T, b: T): T.Output where T: Add { a + b }
    fn operators(): i32 {
        let a = V { x: 1, y: 2 };
        let b = V { x: 3, y: 4 };
        let mut c = a + b;
        c += a;
        let d = -c * 2;
        let s = sum(a, b);
        let k = a.scale(b);
        let cell: Cell = Cell { v: 7 };
        let f = !Flag { on: false };
        // -26 + 11 + 10 + 11 + 11 + 10 + 7 + 1
        d.x + d.y + a * b + s.x + s.y + sum(5, 6) + k.x + k.y + a.scale(10) + cell.v + f as i32
    }"#;

#[test]
fn operators() {
    let src = format!("{OPERATORS}\nfn main(): i32 {{ operators() }}");
    assert_eq!(exit_code(&src), have_clang().then_some(35));
}

/// `Deref` and `DerefMut`: methods and fields found through a generic impl, changed through
/// `deref_mut` (by a `&mut self` method, `+=`, and a method on a `&mut` reference), `*s`
/// read and assigned, and two impls in a row. `derefs()` is 226.
pub(crate) const DEREFS: &str = r#"
    use core.ops.{Deref, DerefMut};
    struct Inner { n: i32 }
    impl Inner {
        fn get(&self): i32 { self.n }
        fn bump(&mut self) { self.n += 1; }
    }
    struct Spanned<T> { span: u32, value: T }
    impl<T> Deref for Spanned<T> { const Target = T; fn deref(&self): &Self.Target { &self.value } }
    impl<T> DerefMut for Spanned<T> { fn deref_mut(&mut self): &mut Self.Target { &mut self.value } }
    struct Wrap { s: Spanned<Inner> }
    impl Deref for Wrap { const Target = Spanned.<Inner>; fn deref(&self): &Spanned<Inner> { &self.s } }
    fn derefs(): i32 {
        let mut s = Spanned { span: 7, value: Inner { n: 1 } };
        s.bump();
        s.n += 10;
        let r = &mut s;
        r.bump();
        let k = Spanned { span: 1, value: 5 };
        let w = Wrap { s: Spanned { span: 2, value: Inner { n: 100 } } };
        *s = Inner { n: s.get() + 1 };
        // 14 + 5 + 100 + 100 + 7
        s.n + *k + w.n + w.get() + s.span as i32
    }"#;

#[test]
fn derefs() {
    let src = format!("{DEREFS}\nfn main(): i32 {{ derefs() }}");
    assert_eq!(exit_code(&src), have_clang().then_some(226));
}

/// Trait objects: calls through vtables from `&dyn`, `&mut dyn`, and `*dyn`, of impls'
/// methods and of defaults; `Trait.f(d)`; a generic function given a `dyn`; a default with
/// `<..>` parameters, which has no slot, run for the `dyn` type; a generic trait and a
/// generic impl; a type with drop glue; and a `dyn` made while compiling, in a global.
/// `dyns()` is 158.
pub(crate) const DYNS: &str = r#"
    trait Shape {
        fn area(&self): u32;
        fn grow(&mut self, by: u32);
        fn twice(&self): u32 { self.area() * 2 }
        fn scaled<T>(&self, _k: T): u32 { self.area() * 3 }
        fn new(): Self;
    }
    struct Sq { side: u32 }
    impl Shape for Sq {
        fn area(&self): u32 { self.side * self.side }
        fn grow(&mut self, by: u32) { self.side += by; }
        fn new(): Self { Sq { side: 1 } }
    }
    struct Rect { w: u32, h: u32 }
    impl Shape for Rect {
        fn area(&self): u32 { self.w * self.h }
        fn grow(&mut self, by: u32) { self.w += by; }
        fn twice(&self): u32 { 50 }
        fn new(): Self { Rect { w: 1, h: 1 } }
    }
    struct Wrap<T> { inner: T }
    impl<T> Shape for Wrap<T> {
        fn area(&self): u32 { @sizeof(T) as u32 }
        fn grow(&mut self, _by: u32) {}
        fn new(): Self { todo() }
    }
    struct Loud { n: u32 }
    impl core.ops.Drop for Loud { fn drop(&mut self) {} }
    impl Shape for Loud {
        fn area(&self): u32 { self.n }
        fn grow(&mut self, _by: u32) {}
        fn new(): Self { Loud { n: 0 } }
    }
    trait Conv<T> { fn conv(&self): T; }
    impl Conv<u8> for Sq { fn conv(&self): u8 { self.side as u8 } }

    fn total(shapes: &[]&dyn Shape): u32 {
        let mut sum = 0;
        for s in shapes { sum += s.area() + s.twice(); }
        sum
    }
    fn bump(s: &mut dyn Shape) { s.grow(1); }
    fn generic<T: Shape>(x: &T): u32 { x.area() }

    const G: &dyn Shape = &Sq { side: 3 };

    fn dyns(): u32 {
        let mut a = Sq { side: 2 };
        bump(&mut a);
        let b = Rect { w: 2, h: 3 };
        let d: &dyn Shape = &a;
        let e = &b as &dyn Shape;
        let w = Wrap { inner: 7 as u64 };
        let dw: *dyn Shape = &w;
        let c: &dyn Conv<u8> = &a;
        let l = Loud { n: 10 };
        let dl: &dyn Shape = &l;
        // (9 + 18) + (6 + 50), 9, 9, 27, 8, 3, 9, 10
        total(&.{ d, e }) + Shape.area(d) + generic(d) + d.scaled(1) + dw->area()
            + c.conv() as u32 + G.area() + dl.area()
    }"#;

/// Supertraits through `dyn`: a `dyn Pet` calls `Named`'s and `Animal`'s methods (`Named`
/// reached two ways), a default of `Animal` calls `Named`'s, `&dyn Pet` becomes
/// `&dyn Animal` and `&dyn Named` (one and two steps, implicitly and with `as` on raw
/// pointers), and a generic function bounded by `Named` takes a `dyn Pet`.
/// `supertraits()` is 732.
pub(crate) const SUPERTRAITS: &str = r#"
    trait Named { fn id(&self): u32; }
    trait Animal: Named {
        fn legs(&self): u32;
        fn both(&self): u32 { self.id() + self.legs() }
    }
    trait Pet: Named + Animal { fn tricks(&self): u32; }

    struct Dog { n: u32 }
    impl Named for Dog { fn id(&self): u32 { self.n } }
    impl Animal for Dog { fn legs(&self): u32 { 4 } }
    impl Pet for Dog { fn tricks(&self): u32 { 20 } }

    fn name_of<T: Named>(x: &T): u32 { x.id() }
    fn as_named(a: &dyn Animal): &dyn Named { a }

    fn supertraits(): u32 {
        let d = Dog { n: 100 };
        let p: &dyn Pet = &d;
        let a: &dyn Animal = p;
        let n: &dyn Named = p;
        let raw = p as *dyn Pet as *dyn Named;
        // 20 + 4 + 100 + 104 + 104 + 100 + 100 + 100 + 100
        p.tricks() + p.legs() + p.id() + p.both() + a.both() + n.id() + as_named(a).id()
            + name_of(p) + raw->id()
    }"#;

/// Trait fields, associated constants read from values, and `dyn`s that say what
/// constants are, through supertraits too.
pub(crate) const TRAIT_MEMBERS: &str = r#"
    use core.iter.Iterator;
    trait Device {
        const ID: u32;
        const NAME: &str = "dev";
        const KIND: type;
        irq: u32;
    }
    trait Pci: Device { const VENDOR: u16; slot: u8; }

    struct Cfg { pad: u8, irq: u32 }
    struct Nic { cfg: Cfg, slot: u8 }
    impl Device for Nic {
        const ID: u32 = 40;
        const NAME: &str = "nic";
        const KIND = u8;
        irq = self.cfg.irq;
    }
    impl Pci for Nic { const VENDOR: u16 = 0x8086; slot = self.slot; }

    struct Uart(u16, u32);
    impl Device for Uart {
        const ID: u32 = 7;
        const KIND = u8;
        irq = self.1;
    }

    struct Count { n: u8, end: u8 }
    impl Iterator for Count {
        const Item = u8;
        fn next(&mut self): Option.<u8> {
            if self.n == self.end { return .None; }
            self.n += 1;
            .Some(self.n)
        }
    }

    fn sum(it: &mut dyn Iterator<Item = u8>): u32 {
        let mut total: u32 = 0;
        loop {
            match it.next() {
                .Some(x) => total += x as u32,
                .None => break,
            }
        }
        total
    }
    fn bump(d: &mut dyn Device<KIND = u8>) { d.irq += d.ID; }
    fn info(d: &dyn Device<KIND = u8>): u32 { let id = &d.ID; *id + d.NAME.len() as u32 + d.irq }
    fn pci(p: &dyn Pci<KIND = u8>): u32 { (p.VENDOR & 0xff) as u32 + p.slot as u32 + p.ID + p.irq }
    fn total<T: Device>(x: &T): u32 { x.ID + x.irq }

    fn trait_members(): u32 {
        let mut n = Nic { cfg: Cfg { pad: 0, irq: 10 }, slot: 3 };
        let mut u = Uart(5, 20);
        let mut c = Count { n: 0, end: 4 };
        bump(&mut n);
        bump(&mut u);
        n.irq += 1;
        // 10 + 43 + 94 + 37 + 228 + 34
        sum(&mut c) + n.ID + u.NAME.len() as u32 + info(&n) + info(&u) + pci(&n) + total(&u)
    }"#;

/// What a `dyn` can be asked about its value's type: `@downcast`, `@dyn_cast` (with a
/// key that says what `Item` is), `@typename_of`, and `@same_type`.
pub(crate) const RTTI: &str = r#"
    trait Device { fn id(&self): u32; }
    #[queryable]
    trait Irq { fn irq(&self): u32; }
    #[queryable]
    trait Dma: Device { fn channel(&self): u32; }
    #[queryable]
    trait Source {
        const Item: type;
        fn take(&mut self): u32;
    }

    struct Nic { n: u32 }
    impl Device for Nic { fn id(&self): u32 { self.n } }
    impl Irq for Nic { fn irq(&self): u32 { 11 } }
    impl Dma for Nic { fn channel(&self): u32 { 3 } }
    impl Source for Nic {
        const Item = u8;
        fn take(&mut self): u32 { self.n += 1; self.n }
    }

    struct Uart { n: u32 }
    impl Device for Uart { fn id(&self): u32 { self.n } }
    impl Source for Uart {
        const Item = u16;
        fn take(&mut self): u32 { 500 }
    }

    fn score(d: &dyn Device): u32 {
        let mut s = d.id();
        match @downcast(Nic, d) {
            .Some(n) => s += n.n * 10,
            .None => {}
        }
        match @dyn_cast(dyn Irq, d) {
            .Some(i) => s += i.irq(),
            .None => s += 1000,
        }
        match @dyn_cast(dyn Dma, d) {
            .Some(x) => s += x.channel() + x.id(),
            .None => {}
        }
        s + @typename_of(d).len() as u32
    }

    fn bytes(d: &mut dyn Device): u32 {
        match @dyn_cast(dyn Source<Item = u8>, d as *mut dyn Device) {
            .Some(src) => src->take(),
            .None => 0,
        }
    }

    fn rtti(): u32 {
        let mut n = Nic { n: 2 };
        let mut u = Uart { n: 5 };
        let same = if @same_type(&n as &dyn Device, &u as &dyn Device) { 100 } else { 0 }
            + if @same_type(&n as &dyn Device, &n as &dyn Irq) { 1 } else { 0 };
        let taken = bytes(&mut n) + bytes(&mut u);
        // 53 + 1009 + 1 + 3
        score(&n) + score(&u) + same + taken
    }"#;

#[test]
fn rtti() {
    let src = format!("{RTTI}\nfn main(): u32 {{ rtti() - 1000 }}");
    assert_eq!(exit_code(&src), have_clang().then_some(66));
}

#[test]
fn trait_members() {
    let src = format!("{TRAIT_MEMBERS}\nfn main(): u32 {{ trait_members() - 300 }}");
    assert_eq!(exit_code(&src), have_clang().then_some(146));
}

#[test]
fn supertraits() {
    let src = format!("{SUPERTRAITS}\nfn main(): u32 {{ supertraits() - 500 }}");
    assert_eq!(exit_code(&src), have_clang().then_some(232));
}

#[test]
fn dyns() {
    let src = format!("{DYNS}\nfn main(): u32 {{ dyns() }}");
    assert_eq!(exit_code(&src), have_clang().then_some(158));
}

#[test]
fn operands_are_worked_out_left_to_right() {
    // `c.x` is read before the call changes it, as an argument and as an operand.
    let src = "struct A { x: i32 }\n\
               fn bump(a: &mut A): i32 { a.x = 100; 1 }\n\
               fn pair(x: i32, y: i32): i32 { x * 10 + y }\n\
               fn main(): i32 { let mut c = A { x: 3 }; let s = c.x + bump(&mut c); c.x = 2; s + pair(c.x, bump(&mut c)) }";
    assert_eq!(exit_code(src), have_clang().then_some(25));
}

#[test]
fn default_methods() {
    let src = format!("{DEFAULTS}\nfn main(): i32 {{ defaults() }}");
    assert_eq!(exit_code(&src), have_clang().then_some(11));
}

#[test]
fn equality() {
    // References compare what they point to, through fields too; raw pointers compare
    // addresses. The exit code is which checks failed.
    let src = format!("{EQUALITY}\nfn main(): u32 {{ (32767 - equality()) % 255 }}");
    assert_eq!(exit_code(&src), have_clang().then_some(0));
}

#[test]
fn drops() {
    // Each value records its letter when dropped. A field moved out goes when it's taken,
    // the rest of its struct with the struct; a value assigned over goes then; a temporary
    // right away; locals in reverse order, fields in order; whatever was moved, not at all.
    let src = r#"extern "C" { fn putchar(c: i32): i32; }
               struct Log { buf: [32]u8, n: usize }
               struct D { id: u8, log: *mut Log }
               impl Drop for D {
                   fn drop(&mut self) {
                       let log = self.log;
                       log->buf[log->n] = self.id;
                       log->n += 1;
                   }
               }
               struct Pair { a: D, x: u32, b: D }
               enum E { Has(D), Not(u8), Two(D, D) }
               fn d(id: u8, log: *mut Log): D { D { id, log } }
               fn take(_d: D) {}
               fn record(log: *mut Log, cond: bool) {
                   let _first = d(b'a', log);
                   let second = d(b'b', log);
                   let pair = Pair { a: d(b'c', log), x: 1, b: d(b'd', log) };
                   take(pair.a);
                   if cond { take(second); }
                   let mut r = d(b'e', log);
                   r = d(b'f', log);
                   let _e = E.Two(d(b'g', log), d(b'h', log));
                   let _n = E.Not(1);
                   let _arr: [2]D = .{ d(b'i', log), d(b'j', log) };
                   let _o: Option<D> = .Some(d(b'k', log));
                   d(b'l', log);
                   take(r);
               }
               fn run(cond: bool): Log {
                   let mut log = Log { buf: .{ 0; 32 }, n: 0 };
                   record(&mut log, cond);
                   log
               }
               fn print(log: &Log) {
                   let mut i: usize = 0;
                   while i < log.n { putchar(log.buf[i] as i32); i += 1; }
                   putchar(10);
               }
               const AT_COMPILE_TIME: Log = run(true);
               fn main() {
                   print(&run(true));
                   print(&run(false));
                   print(&AT_COMPILE_TIME);
               }"#;
    let Some(exit) = run(src) else { return };
    // The compile-time run (the last line) agrees.
    assert_eq!(
        exit,
        Exit::Code(0, "cbelfkijghda\ncelfkijghdba\ncbelfkijghda\n".to_string())
    );
}

#[test]
fn repeated_arrays() {
    // `[value; n]` of a value known only at run time: scalars, `bool`s, structs.
    let src = "struct P { x: u8, y: u32 }
               impl Copy for P {}
               fn fill(x: u32): [5]u32 { .{ x; 5 } }
               fn main(): u32 {
                   let a = fill(7);
                   let ok: bool = a[0] == 7;
                   let b: [3]bool = .{ ok; 3 };
                   let p = P { x: 2, y: 9 };
                   let ps: [100]P = .{ p; 100 };
                   let one: [1]u8 = .{ a[1] as u8; 1 };
                   let mut sum: u32 = 0;
                   let mut i: usize = 0;
                   while i < 100 { sum += ps[i].x as u32 + ps[i].y; i += 1; }
                   (sum + a[4] + if b[2] { 1 } else { 0 } + one[0] as u32) % 256
               }";
    // 100 * 11 + 7 + 1 + 7
    assert_eq!(exit_code(src), have_clang().then_some(1115 % 256));
}

#[test]
fn byte_and_c_strings() {
    let src = r#"extern "C" { fn puts(s: *u8): i32; fn putchar(c: i32): i32; }
               fn main(): i32 {
                   puts(c"hi");
                   puts(c"h\xC3\xA9llo");
                   let bytes = b"ab\n";
                   let mut i: usize = 0;
                   while i < bytes.len() { putchar(bytes[i] as i32); i += 1; }
                   (b'z' - b'a') as i32
               }"#;
    let Some(exit) = run(src) else { return };
    assert_eq!(exit, Exit::Code(25, "hi\nhéllo\nab\n".to_string()));
    // A pointer made from an integer.
    let ir = ir(
        "fn main(): usize { let p = 0xb8000 as *mut u16; p as usize }",
        false,
    )
    .unwrap();
    assert!(ir.contains("inttoptr (i64 753664 to ptr)"), "{ir}");
}

#[test]
fn failed_assertions_trap() {
    let src = "fn main(): i32 {
                   let mut x: u8 = 250;
                   let mut i = 0;
                   while i < 10 { x += 1; i += 1; }
                   0
               }";
    assert_eq!(run(src), have_clang().then_some(Exit::Signal));
    let src = "fn get(i: usize): u8 { let a: [3]u8 = .{ 1, 2, 3 }; a[i] }
               fn main(): i32 { get(3) as i32 }";
    assert_eq!(run(src), have_clang().then_some(Exit::Signal));
}

#[test]
fn ir_for_c() {
    let ir = ir(
        r#"extern "C" { fn takes(a: u8, b: i16, c: bool, d: *u8): i8; }
           fn main() { let x: u8 = 0; takes(1, 2, true, &x); }"#,
        false,
    )
    .unwrap();
    assert!(
        ir.contains(r#"declare signext i8 @"takes"(i8 zeroext, i16 signext, i1 zeroext, ptr)"#),
        "{ir}"
    );
    assert!(
        ir.contains(r#"define internal void @"ochre:main"()"#),
        "{ir}"
    );
}

#[test]
fn what_cant_be_compiled_yet() {
    let errors = |src| ir(src, true).unwrap_err();
    assert_eq!(
        errors(r#"extern "sysv64" { fn f(); } fn main() { f(); }"#),
        ["the LLVM backend can't compile `extern \"sysv64\"` functions yet"]
    );
    assert_eq!(
        errors(r#"extern "C" { fn f(s: &str); } fn main() { f("x"); }"#),
        ["the LLVM backend can't compile passing a `&str` to or from C yet"]
    );
    assert_eq!(
        errors(r#"extern "C" { fn f(x: u24); } fn main() { f(1); }"#),
        ["C has no type like `u24`, so it can't be passed to or from C"]
    );
    assert_eq!(
        errors("fn helper() {}"),
        ["there's no `fn main` for the program to start at"]
    );
    assert_eq!(
        errors("fn main(): bool { true }"),
        ["`main` returns `bool`, but it has to return `()` or an integer"]
    );
}

#[test]
fn question_mark() {
    let prelude = crate::eval::tests::TRY_PRELUDE;
    // `coded(6)` stops at `half(3)`, its `u8` error made a `Code`: 3 + 1 + 103.
    let src = format!(
        "{prelude}\
fn quarter(x: u32): Res.<u32, u8> {{ let h = half(x)?; .Ok(half(h)?) }}
fn coded(x: u32): Res.<u32, Code> {{ .Ok(quarter(x)? + 1) }}
fn val(r: Res.<u32, Code>): u32 {{ match r {{ .Ok(v) => v, .Err(c) => c.n }} }}
fn main(): i32 {{ (val(coded(12)) + val(coded(6))) as i32 }}"
    );
    assert_eq!(exit_code(&src), have_clang().then_some(4 + 103));
}

#[test]
fn values_into_unions() {
    // A member's value goes in its variant; a smaller union's is re-tagged. The variants
    // are in the members' order, so `bool | u32 | u8` tags them 0, 1, 2, and the value is
    // after the tag, at the `u32`'s alignment.
    let src = "\
fn widen(x: u8 | bool): u8 | bool | u32 { x }
fn wrap(x: u8): u8 | bool { x }
fn byte(x: bool | u32 | u8, at: usize): u8 { let p = &x as *u8; ((p as usize + at) as *u8)->* }
fn main(): i32 {
    let a = widen(wrap(7));
    let b = widen(true);
    let c: bool | u32 | u8 = 9 as u32;
    (byte(a, 0) * 64 + byte(a, 4) * 8 + byte(b, 0) * 4 + byte(c, 0)) as i32
}";
    assert_eq!(exit_code(src), have_clang().then_some(2 * 64 + 7 * 8 + 1));
    // Each value is dropped once, wherever it was moved to.
    let src = "\
static mut DROPS: u32 = 0;
struct D { id: u32 }
impl Drop for D { fn drop(&mut self) { DROPS += self.id; } }
fn widen(x: D | bool): D | bool | u32 { x }
fn make(id: u32): D | bool { D { id: id } }
fn main(): i32 {
    {
        let _a = widen(make(1));
        let _b = widen(true);
        let _c: D | u8 = D { id: 10 };
        let _ = widen(make(100));
    }
    DROPS as i32
}";
    assert_eq!(exit_code(src), have_clang().then_some(111));
}

#[test]
fn matching_unions() {
    // A pattern is for one member: a variant (by `.Name` or `Enum.Name`), a value, a
    // range, a struct, or the member's whole type; `as` binds what it narrows to.
    let src = "\
enum IoError { Timeout, BadSector(u32) }
enum ParseError { Eof, Bad(u8) }
struct Point { x: u8, y: u8 }
fn code(e: IoError | ParseError | u8 | Point): u32 {
    match e {
        .Timeout => 1,
        IoError.BadSector(n) => 100 + n,
        .Eof => 2,
        .Bad(b) => 200 + b as u32,
        0 => 3,
        1..=9 => 4,
        u8 as n => 300 + n as u32,
        Point { x, y } => 1000 + x as u32 * 10 + y as u32,
    }
}
fn whole(e: IoError | ParseError | u8): u32 {
    match e {
        IoError as io => match io { .Timeout => 1, .BadSector(n) => n },
        ParseError | u8 as rest => small(rest),
    }
}
fn small(x: ParseError | u8): u32 { match x { ParseError => 50, u8 as n => n as u32 } }
fn by_ref(e: &(IoError | u8)): u32 {
    match e {
        .BadSector(n) => *n,
        IoError => 7,
        u8 as n => *n as u32 + 1,
    }
}
fn main(): i32 {
    let a = code(IoError.BadSector(5)) + code(ParseError.Bad(3)) + code(5);
    let b = code(Point { x: 1, y: 2 }) + code(40);
    let c = whole(IoError.BadSector(9)) + whole(ParseError.Eof) + whole(77);
    let x: IoError | u8 = 3;
    (a + b + c + by_ref(&x)) as i32 - 1700
}";
    assert_eq!(
        exit_code(src),
        have_clang().then_some(105 + 203 + 4 + 1012 + 340 + 9 + 50 + 77 + 4 - 1700)
    );
    // What `as` binds is moved out, by member or converted to a smaller union, and each
    // value is dropped once; a guard that fails leaves the value for the next arm.
    let src = "\
static mut DROPS: u32 = 0;
struct D { id: u32 }
impl Drop for D { fn drop(&mut self) { DROPS += self.id; } }
struct E { id: u32 }
impl Drop for E { fn drop(&mut self) { DROPS += self.id * 2; } }
fn keep(x: D | E): u32 { match x { D as d => d.id, E as e => e.id } }
fn sub(x: D | E | u8): u32 {
    match x {
        D | E as _de if false => 0,
        D | E as de => keep(de),
        u8 as n => n as u32,
    }
}
fn main(): i32 {
    let total = sub(D { id: 1 }) + sub(E { id: 10 }) + sub(5);
    (DROPS * 10 + total) as i32 - 200
}";
    assert_eq!(
        exit_code(src),
        have_clang().then_some((1 + 20) * 10 + 16 - 200)
    );
}

#[test]
fn union_members_from_what_is_written() {
    // Where a union is wanted, `.Name`, an imported variant, `.{ .. }` and a tuple are each
    // of the one member they can be; a pattern type's value goes in as its base type's.
    let src = "\
use core.option.Option.None;
enum IoError { Timeout, Bad(u32) }
const Pair = [2]u8;
struct Point { x: u8, y: u8 }
fn none(): Option<u8> | IoError { .None }
fn some(): Option<u8> | IoError { .Some(4) }
fn bare(): Option<u8> | IoError { None }
fn timeout(): Option<u8> | IoError { .Timeout }
fn bad(): IoError | bool { .Bad(6) }
fn pt(): Point | u8 { .{ x: 1, y: 2 } }
fn arr(): [2]u8 | bool { .{ 3, 4 } }
fn tup(): (u8, u8) | bool { (5, 6) }
fn pat(x: u8 is 1..): u8 | bool { x }
fn v(o: Option<u8> | IoError | u8 | Point | [2]u8 | (u8, u8) | bool): u32 {
    match o {
        .None => 1,
        .Some(n) => n as u32,
        .Timeout => 2,
        .Bad(n) => n,
        Point { x, y } => (x + y) as u32,
        u8 as n => n as u32,
        Pair as a => (a[0] * a[1]) as u32,
        (a, b) => (a + b) as u32 * 10,
        bool => 0,
    }
}
fn widen(x: Option<u8> | IoError): Option<u8> | IoError | u8 | Point | [2]u8 | (u8, u8) | bool { x }
fn main(): i32 {
    let total = v(widen(none())) + v(widen(some())) + v(widen(bare())) + v(widen(timeout()))
        + v(bad()) + v(pt()) + v(arr()) + v(tup()) + v(pat(9));
    total as i32
}";
    assert_eq!(
        exit_code(src),
        have_clang().then_some(1 + 4 + 1 + 2 + 6 + 3 + 12 + 110 + 9)
    );
}

#[test]
fn question_mark_widens_into_unions() {
    let prelude = crate::eval::tests::TRY_PRELUDE;
    let src = format!(
        "{prelude}\
enum IoError {{ Timeout, BadSector(u32) }}
enum ParseError {{ Eof, Bad(u8) }}
fn read(n: u32): Res<u32, IoError> {{ if n == 0 {{ .Err(.Timeout) }} else if n > 100 {{ .Err(.BadSector(n)) }} else {{ .Ok(n) }} }}
fn parse(n: u32): Res<u32, ParseError> {{ if n == 7 {{ .Err(.Bad(7)) }} else {{ .Ok(n * 2) }} }}
fn load(n: u32): Res<u32, IoError | ParseError> {{ .Ok(parse(read(n)?)?) }}
fn outer(n: u32): Res<u32, u8 | @return_type(load).Error> {{
    let x = load(n)?;
    if x == 4 {{ return .Err(9); }}
    .Ok(x)
}}
fn code(r: Res<u32, IoError | ParseError | u8>): u32 {{
    match r {{
        .Ok(v) => v,
        .Err(.Timeout) => 1,
        .Err(.BadSector(n)) => n - 190,
        .Err(ParseError as p) => match p {{ .Eof => 0, .Bad(b) => 20 + b as u32 }},
        .Err(u8 as n) => 30 + n as u32,
    }}
}}
fn main(): i32 {{ (code(outer(5)) + code(outer(0)) + code(outer(200)) + code(outer(7)) + code(outer(2))) as i32 }}"
    );
    assert_eq!(
        exit_code(&src),
        have_clang().then_some(10 + 1 + 10 + 27 + 39)
    );
}

#[test]
fn allocation_intrinsics() {
    // Writing into and reading out of raw memory without a drop, dropping a `dyn` in place,
    // the size and alignment behind a pointer, and the byte copies.
    let src = r#"extern "C" { fn malloc(n: usize): *mut u8; fn free(p: *mut u8); }
use core.ops.Deref;
static mut DROPS: u32 = 0;
struct D { id: u32 }
impl Drop for D { fn drop(&mut self) { DROPS += self.id; } }
trait Show { fn id(&self): u32; }
impl Show for D { fn id(&self): u32 { self.id } }

struct Box<T> { ptr: *mut T }
impl<T> Box<T> {
    fn new(value: T): Box<T> {
        let p = malloc(@sizeof(T)) as *mut T;
        @ptr_write(p, value);
        Box { ptr: p }
    }
    fn into_inner(self): T {
        let v = @ptr_read(self.ptr);
        free(self.ptr as *mut u8);
        v
    }
}
fn drop_box_dyn(p: *mut dyn Show): u32 {
    let n = @sizeof_val(p) + @alignof_val(p) * 100;
    @drop_in_place(p);
    free(p as *mut u8);
    n as u32
}

fn main(): i32 {
    // write, then read back out: moved once, dropped once (by `d` at the end of main's block)
    let b = Box.<D>.new(D { id: 1 });
    let d = b.into_inner();
    // a dyn: dropped through the vtable
    let b2 = Box.<D>.new(D { id: 10 });
    let p: *mut dyn Show = b2.ptr;
    let n = drop_box_dyn(p);           // size 4 + align 4*100 = 404
    // memcpy / memmove / memset on a buffer
    let buf = malloc(8);
    @memset(buf, 7, 8);
    let src: [4]u8 = .{ 1, 2, 3, 4 };
    @memcpy(buf, &src as *u8, 4);       // 1 2 3 4 7 7 7 7
    @memmove(buf.add(1), buf, 4);       // 1 1 2 3 4 7 7 7
    let mut sum: u32 = 0;
    let mut i: usize = 0;
    while i < 8 { sum = sum * 2 + buf.add(i)->* as u32; i += 1; }
    free(buf);
    let s: &[]u8 = &src;
    let slice_size = @sizeof_val(s) as u32;  // 4
    {
        let _keep = d;
    }
    (DROPS + n % 100 + slice_size * 10 + sum % 7) as i32
}"#;
    assert_eq!(exit_code(src), have_clang().then_some(11 + 4 + 40));
}

#[test]
fn generic_defaults() {
    // `Vec<T, A = Global>`: the default fills in a type, a type's items, an impl's type, and
    // a literal's parameters.
    let src = r#"struct Global {}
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
struct Pair<T, U = T> { a: T, b: U }
fn sum(p: Pair<u8>): u32 { p.a as u32 + p.b as u32 }
fn main(): i32 {
    let arena = Arena { n: 7 };
    let a: Vec<u8> = Vec.<u8>.new(3);
    let b = Vec.<u8, &Arena>.with(4, &arena);
    let p = Pair { a: 10 as u8, b: 20 };
    (a.id() + b.id() * 10 + a.first as u32 + b.first as u32 * 10 + sum(p)) as i32
}"#;
    assert_eq!(exit_code(src), have_clang().then_some(1 + 70 + 3 + 40 + 30));
}

#[test]
fn associated_calls_work_out_the_type() {
    // `Vec.new(x)` and `W.with(x)` with their `<..>` parameters left out, and `S.empty()`
    // from the type wanted.
    let src = r#"struct Global {}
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
const K: S<u8> = S.empty();
fn main(): i32 {
    let v = Vec.new(40 as u8);
    let w = W.with(2 as u8);
    let e: S<u8> = S.empty();
    (v.first + w.get() + e.p as usize as u8) as i32
}"#;
    assert_eq!(exit_code(src), have_clang().then_some(42));
}

#[test]
fn unit_structs() {
    // Errors as structs with no fields, made and matched by name.
    let src = r#"struct OutOfMemory;
struct BadAlign;
fn only(n: u32): Result<u32, OutOfMemory> {
    if n == 0 { return .Err(OutOfMemory); }
    .Ok(n)
}
fn alloc(n: u32): Result<u32, OutOfMemory | BadAlign> {
    if n == 3 { return .Err(BadAlign); }
    let v = only(n)?;
    .Ok(v)
}
fn code(n: u32): u32 {
    match alloc(n) {
        .Ok(v) => v,
        .Err(OutOfMemory) => 10,
        .Err(BadAlign) => 20,
    }
}
fn main(): i32 { (code(0) + code(3) + code(5)) as i32 }"#;
    assert_eq!(exit_code(src), have_clang().then_some(35));
}

#[test]
fn aliases() {
    // Matched as what they stand for: by impls, and to find a function's `<..>` parameters.
    let src = r#"struct IoError;
const Result<T, E = IoError> = core.result.Result<T, E>;
const R2<T> = Result<T>;
const Buf<const N: usize> = [N]u8;
const Pair<T> = (T, *T);
trait Size { fn size(&self): usize; }
impl<T> Size for Result<T> { fn size(&self): usize { 1 } }
impl<const N: usize> Size for Buf<N> { fn size(&self): usize { N } }
fn len<const N: usize>(_b: &Buf<N>): usize { N }
fn first<T>(p: Pair<T>): T { p.0 }
fn nested<T>(r: R2<T>, d: T): T { match r { .Ok(v) => v, .Err(_) => d } }
fn f(n: u32): u32 {
    const Twice<T> = (T, T);
    let t: Twice<u32> = (n, 1);
    t.0 + t.1
}
fn main(): i32 {
    let b: Buf<5> = .{0, 0, 0, 0, 0};
    let r: Result<u8> = .Ok(2);
    let x: u8 = 9;
    let q: Pair<u8> = (4, &x as *u8);
    (len(&b) + b.size() + r.size()) as i32 + first(q) as i32 * 10 + nested(r, 0) as i32 * 100 + f(2) as i32
}"#;
    assert_eq!(exit_code(src), have_clang().then_some(254));
}

#[test]
fn is_constant() {
    // `true` for a constant and in code running while compiling, `false` for a variable at
    // run time. Its argument isn't run.
    let src = r#"extern "C" { fn abs(x: i32): i32; }
const fn mag(x: i32): i32 { if @is_constant(x) { if x < 0 { -x } else { x } } else { abs(x) * 10 } }
fn f(n: i32): bool { @is_constant(n) }
fn g(n: i32): i32 { let mut k = 0; @is_constant({ k += 1; n }); k }
const K = 3;
const C = mag(-4);
const D = f(1);
fn main(): i32 {
    let v: i32 = 7;
    let flags = (@is_constant(K + 1) as i32) + (@is_constant(v) as i32) * 2 + (f(2) as i32) * 4
        + (D as i32) * 8 + g(1) * 16;
    if flags != 9 { return flags; }
    mag(-5) + C
}"#;
    assert_eq!(exit_code(src), have_clang().then_some(54));
}

#[test]
fn untyped_values_made_by_code_that_runs() {
    // `{ bump(); 5 }` is untyped, but it runs: it's a variable, not worked out while
    // compiling. `if` on a constant, and `HUGE >> 98`, are worked out exactly.
    let src = r#"static mut N: u32 = 0;
const HUGE = 1 << 100;
fn bump(): u32 { N += 1; N }
fn f(): u8 { HUGE >> 98 }
fn main(): i32 {
    let x = { bump(); 5 };
    let z = if true { 10 } else { 20 };
    let a: u8 = z;
    x + N as i32 + a as i32 + f() as i32
}"#;
    assert_eq!(exit_code(src), have_clang().then_some(20));
}

#[test]
fn integer_widths() {
    // `@unsigned_int(N)` in an impl's type covers every width: `N` is found from the type.
    let src = r#"trait Conv<T> { fn conv(value: T): Option<Self>; }
impl<const N: u16, const M: u16> Conv<@unsigned_int(M)> for @unsigned_int(N) {
    fn conv(value: @unsigned_int(M)): Option<Self> {
        let r = value as Self;
        if r as @unsigned_int(M) == value { .Some(r) } else { .None }
    }
}
impl<const N: u16, const M: u16> Conv<@signed_int(M)> for @unsigned_int(N) {
    fn conv(value: @signed_int(M)): Option<Self> {
        let r = value as Self;
        if value >= 0 && r as @signed_int(M) == value { .Some(r) } else { .None }
    }
}
trait Max { const MAX: Self; }
impl<const N: u16> Max for @unsigned_int(N) { const MAX: Self = !(0 as Self); }
const U<const N: u16> = @unsigned_int(N);
trait Bits { const BITS: u16; }
impl<const N: u16> Bits for U<N> { const BITS: u16 = N; }
fn wide(n: u16): type { @signed_int(n * 2) }
fn get(o: Option<u8>): i32 { match o { .Some(v) => v as i32, .None => 1 } }
fn main(): i32 {
    let big: u32 = 300;
    let small: u32 = 20;
    let w: wide(4) = -100;
    let mut rc = get(u8.conv(big)) + get(u8.conv(small)) + get(u8.conv(-1 as i8)) + get(u8.conv(30 as i16));
    if u3.MAX == 7 && u24.BITS == 24 && @sizeof(wide(4)) == 1 && w < 0 { rc += 100 }
    rc
}"#;
    assert_eq!(exit_code(src), have_clang().then_some(152));
}

#[test]
fn impls_of_a_generic_trait_with_open_arguments() {
    // `u16.conv(x)` picks among the blanket impl, the width-generic one (`F` from `x`) and
    // the `usize` one; `Self.E` in each impl is its own.
    let src = r#"trait Conv<T> { const E: type; fn conv(value: T): Result<Self, Self.E>; }
impl<T> Conv<T> for T { const E: type = !; fn conv(value: T): Result<T, !> { .Ok(value) } }
impl<const F: u16, const T: u16> Conv<@unsigned_int(F)> for @unsigned_int(T) where F != T {
    const E = u8;
    fn conv(value: @unsigned_int(F)): Result<Self, Self.E> { if F <= T { .Ok(value as Self) } else { .Err(1) } }
}
impl<const B: u16> Conv<usize> for @unsigned_int(B) {
    const E = u8;
    fn conv(value: usize): Result<Self, Self.E> { .Ok(value as Self) }
}
fn main(): i32 {
    let a: u8 = 200; let b: u16 = 7; let c: usize = 3; let d: u32 = 1;
    let mut rc = 0;
    match u16.conv(a) { .Ok(v) => rc += v as i32, .Err(_) => {} }
    match u16.conv(b) { .Ok(v) => rc += v as i32, .Err(_) => {} }
    match u16.conv(c) { .Ok(v) => rc += v as i32, .Err(_) => {} }
    match u16.conv(d) { .Ok(_) => {}, .Err(e) => rc += e as i32 * 10 }
    rc
}"#;
    assert_eq!(exit_code(src), have_clang().then_some(220));
}

#[test]
fn targets_from_triples() {
    let rv = Target::from_triple("riscv64-unknown-none-elf").unwrap();
    assert!(
        rv.freestanding && rv.sign_extends_int32 && rv.triple == Some("riscv64-unknown-none-elf")
    );
    assert!(
        Target::from_triple("riscv64-unknown-elf")
            .unwrap()
            .freestanding
    );
    assert!(
        !Target::from_triple("riscv64-unknown-linux-gnu")
            .unwrap()
            .freestanding
    );
    // Standard AArch64 doesn't extend small integers; Apple's does.
    assert!(
        !Target::from_triple("aarch64-unknown-none")
            .unwrap()
            .extends_small_ints
    );
    assert!(
        Target::from_triple("arm64-apple-macosx")
            .unwrap()
            .extends_small_ints
    );
    assert!(Target::from_triple("mips-unknown-none").is_err());
}

#[test]
fn c_abi_on_riscv64() {
    // A 32-bit integer is sign-extended, unsigned or not; narrower ones by their sign. With
    // no libc, `memcpy` and the like are given, weak; and there's no C `main`.
    let src = "extern \"C\" { fn ext(a: u32, b: u8): u32; }\n\
               extern \"C\" fn f(a: u32, b: u8, c: i16, d: u64): u32 { ext(a, b) }\n\
               extern \"C\" fn halt(): ! { loop {} }";
    let ir = ir_for(
        src,
        false,
        Target::from_triple("riscv64-unknown-none-elf").unwrap(),
    )
    .unwrap();
    for line in [
        "target triple = \"riscv64-unknown-none-elf\"",
        "declare signext i32 @\"ext\"(i32 signext, i8 zeroext)",
        "define signext i32 @\"f\"(i32 signext %a1, i8 zeroext %a2, i16 signext %a3, i64 %a4) {",
        "define void @\"halt\"() noreturn {",
        "define weak ptr @\"memcpy\"(ptr %d, ptr %s, i64 %len) \"no-builtins\" {",
    ] {
        assert!(ir.lines().any(|l| l == line), "no `{line}` in:\n{ir}");
    }
    assert!(!ir.contains("@main"), "{ir}");
}

#[test]
fn volatile_access() {
    let src = "fn main(): i32 {\n\
                   let mut x: u32 = 5;\n\
                   @volatile_write(&mut x as *mut u32, 7);\n\
                   let mut ok = false;\n\
                   @volatile_write(&mut ok as *mut bool, true);\n\
                   if @volatile_read(&ok as *bool) { @volatile_read(&x as *u32) as i32 } else { 1 }\n\
               }";
    assert_eq!(exit_code(src), have_clang().then_some(7));
}

/// Whether a RISC-V kernel can be built and run here: `clang` with its RISC-V backend,
/// `ld.lld`, and QEMU.
fn can_boot_riscv64() -> bool {
    let has = |cmd: &str, arg: &str| {
        Command::new(cmd)
            .arg(arg)
            .output()
            .is_ok_and(|o| o.status.success())
    };
    has("qemu-system-riscv64", "--version")
        && has("ld.lld", "--version")
        && Command::new("clang")
            .arg("-print-targets")
            .output()
            .is_ok_and(|o| String::from_utf8_lossy(&o.stdout).contains("riscv64"))
}

#[test]
fn boots_on_riscv64() {
    // A kernel for QEMU's `virt` machine. `_start`, in assembly, sets `sp` to the top of
    // `BOOT_STACK`, exported with `#[no_mangle]`, and calls `kmain`. That writes to the UART,
    // and exits through the test device with 42 if: a struct copied by value (with
    // `memcpy`) sums right; `MAGIC`, which nothing refers to, is where the linker script put
    // its section; and `TABLE` is aligned as its type asks.
    if !can_boot_riscv64() {
        eprintln!("skipped: no `qemu-system-riscv64`, `ld.lld`, or RISC-V `clang`");
        return;
    }
    let src = r#"struct Big { words: [32]u64 }
#[align(4096)]
struct PageTable { entries: [512]u64 }
#[no_mangle]
#[align(16)]
static mut BOOT_STACK: [16384]u8 = [16384]u8 { 0; 16384 };
#[link_section = ".magic"]
static MAGIC: u32 = 0x4f434852;
static mut TABLE: PageTable = PageTable { entries: [512]u64 { 0; 512 } };
fn put(s: &str) {
    let uart = 0x10000000 as *mut u8;
    for b in s.as_bytes() { @volatile_write(uart, *b); }
}
fn sum(b: Big): u64 {
    let mut total: u64 = 0;
    for w in &b.words { total += *w; }
    total
}
fn exit(code: u32): ! {
    @volatile_write(0x100000 as *mut u32, (code << 16) | 0x3333);
    loop {}
}
extern "C" fn kmain(): ! {
    put("hello from ochre\n");
    let mut b = Big { words: [32]u64 { 0; 32 } };
    b.words[3] = 40;
    b.words[31] = 2;
    let copy = b;
    if @volatile_read(0x80100000 as *u32) != 0x4f434852 { exit(1) }
    if (&TABLE as *PageTable as usize) % 4096 != 0 { exit(2) }
    exit(sum(copy) as u32)
}"#;
    let start = ".section .text.init\n.global _start\n_start:\n    la sp, BOOT_STACK\n    li t0, 16384\n    add sp, sp, t0\n    \
                 call kmain\n1:  wfi\n    j 1b\n";
    let script = "ENTRY(_start)\nSECTIONS {\n    . = 0x80000000;\n    .text : { *(.text.init) *(.text*) }\n    \
                  .rodata : { *(.rodata*) }\n    .data : { *(.data*) *(.sdata*) }\n    .bss : { *(.bss*) *(.sbss*) }\n    \
                  . = 0x80100000;\n    .magic : { KEEP(*(.magic)) }\n}\n";
    let target = Target::from_triple("riscv64-unknown-none-elf").unwrap();
    let ir = ir_for(src, false, target)
        .unwrap_or_else(|errors| panic!("failed to compile: {errors:#?}"));
    let dir = std::env::temp_dir().join(format!("ochre-rv64-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    let (start_s, ld, elf) = (
        dir.join("start.S"),
        dir.join("kernel.ld"),
        dir.join("kernel.elf"),
    );
    std::fs::write(&start_s, start).unwrap();
    std::fs::write(&ld, script).unwrap();
    let args = [
        "-mcmodel=medany".to_string(),
        "-T".to_string(),
        ld.display().to_string(),
        start_s.display().to_string(),
    ];
    let options = super::LinkOptions {
        target,
        object: false,
        args: &args,
    };
    super::link(&ir, &elf, &options).unwrap_or_else(|msg| panic!("{msg}\n{ir}"));
    let mut qemu = Command::new("qemu-system-riscv64")
        .args([
            "-machine", "virt", "-bios", "none", "-display", "none", "-monitor", "none", "-serial",
            "stdio", "-kernel",
        ])
        .arg(&elf)
        .stdout(std::process::Stdio::piped())
        .spawn()
        .expect("QEMU starts");
    let deadline = std::time::Instant::now() + std::time::Duration::from_secs(20);
    let status = loop {
        if let Some(status) = qemu.try_wait().unwrap() {
            break status;
        }
        if std::time::Instant::now() > deadline {
            let _ = qemu.kill();
            panic!("the kernel didn't exit");
        }
        std::thread::sleep(std::time::Duration::from_millis(50));
    };
    let mut out = String::new();
    std::io::Read::read_to_string(&mut qemu.stdout.take().unwrap(), &mut out).unwrap();
    let _ = std::fs::remove_dir_all(&dir);
    assert_eq!(
        (status.code(), out.as_str()),
        (Some(42), "hello from ochre\n")
    );
}

#[test]
fn placement_attributes() {
    // `#[align]` on a type changes its layout; on a `static` or function, its address.
    // `#[link_section]` keeps what it places with `@llvm.used`; `#[no_mangle]` exports.
    let src = "#[align(4096)] struct PageTable { entries: [4]u64 }\n\
               #[no_mangle] static mut ROOT: PageTable = PageTable { entries: [4]u64 { 0; 4 } };\n\
               #[link_section = \".text.init\"] static HEADER: u32 = 7;\n\
               #[align(64)] static mut STACK: [16]u8 = [16]u8 { 0; 16 };\n\
               #[no_mangle] fn helper(x: u32): u32 { x + 1 }\n\
               #[link_section = \".text.trap\"] #[align(4)] extern \"C\" fn trap() {}\n\
               extern \"C\" fn use_stack(): u8 { STACK[0] }";
    let ir = ir_for(
        src,
        false,
        Target::from_triple("riscv64-unknown-none-elf").unwrap(),
    )
    .unwrap();
    for line in [
        "@\"ROOT\" = global <{ [4096 x i8] }> <{ [4096 x i8] zeroinitializer }>, align 4096",
        "@\"ochre:HEADER\" = internal constant <{ [4 x i8] }> <{ [4 x i8] c\"\\07\\00\\00\\00\" }>, section \".text.init\", align 4",
        "@\"ochre:STACK\" = internal global <{ [16 x i8] }> <{ [16 x i8] zeroinitializer }>, align 64",
        "define i32 @\"helper\"(i32 %a1) {",
        "define void @\"trap\"() section \".text.trap\" align 4 {",
        "@llvm.used = appending global [2 x ptr] [ptr @\"ochre:HEADER\", ptr @\"trap\"], section \"llvm.metadata\"",
    ] {
        assert!(ir.lines().any(|l| l == line), "no `{line}` in:\n{ir}");
    }
}

#[test]
fn exported_names_are_unique() {
    let src = "mod n { #[no_mangle] pub fn kmain() {} }\nextern \"C\" fn kmain() {}";
    assert_eq!(
        ir_for(src, false, Target::host()).unwrap_err(),
        ["two definitions are exported as `kmain`"]
    );
}
