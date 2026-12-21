use crate::eval::tests::check_types;

/// The types `--types` shows for `src`, which must compile without errors.
fn types(src: &str) -> String {
    let (types, diags) = check_types(src);
    assert!(
        diags
            .iter()
            .all(|d| d.level != crate::diagnostics::Level::Error),
        "unexpected errors: {diags:#?}"
    );
    types
}

/// The message of each error for `src`.
fn errors(src: &str) -> Vec<String> {
    check_types(src)
        .1
        .into_iter()
        .filter(|d| d.level == crate::diagnostics::Level::Error)
        .map(|d| d.msg)
        .collect()
}

/// The message of each warning for `src`.
fn warnings(src: &str) -> Vec<String> {
    check_types(src)
        .1
        .into_iter()
        .filter(|d| d.level == crate::diagnostics::Level::Warning)
        .map(|d| d.msg)
        .collect()
}

#[test]
fn literals_take_their_type_from_later_use() {
    // `total` and `i` start untyped; `+= xs[i]` and `< xs.len()` decide them.
    assert_eq!(
        types(
            "fn sum(xs: &[]u32): u32 {\n\
                 let mut total = 0;\n\
                 let mut i = 0;\n\
                 while i < xs.len() { total += xs[i]; i += 1; }\n\
                 total\n\
             }\n\
             fn pick(c: bool): f64 { let x = if c { 1.5 } else { 2 }; x }\n\
             fn shift(n: u32): u32 { 1 << n }"
        ),
        "\
fn sum
    xs: &[]u32
    total: u32
    i: usize
fn pick
    c: bool
    x: f64
fn shift
    n: u32
"
    );
    // What nothing decides gets the default type: `i32`, or for a float, `f64`.
    assert_eq!(
        types(
            "fn f() {\n\
                 let mut i = 0;\n\
                 let mut x = 1;\n\
                 x = 0.5;\n\
                 for j in 0..10 { }\n\
             }\n\
             fn big<T>(a: T, b: T): T { if a > b { a } else { b } }\n\
             fn g() { let m = big(1, 2); }"
        ),
        "\
fn f
    i: i32
    x: f64
    j: i32
fn g
    m: i32
fn big.<i32>
    const T: type = i32
    a: i32
    b: i32
"
    );
    assert_eq!(
        errors("fn f() { let mut i = 3_000_000_000; }"),
        ["literal out of range for `i32`"]
    );
    // A float can't become an integer, nor an integer variable an integer once it's held
    // a float.
    assert_eq!(
        errors("fn f(): u32 { let mut v = 0; v = 1.5; let w: u32 = v; w }"),
        ["mismatched types"]
    );
}

#[test]
fn untyped_lets_are_constants() {
    assert_eq!(
        types(
            "fn count(): u8 {\n\
                 let n = 4;\n\
                 let arr: [n]u8 = .{ 1, 2, 3, 4 };\n\
                 let mut c = 0;\n\
                 for x in arr { c += x; }\n\
                 for i in 0..n { c += i; }\n\
                 c\n\
             }"
        ),
        "\
fn count
    const n: {integer} = 4
    arr: [4]u8
    c: u8
    x: u8
    i: u8
"
    );
    assert_eq!(
        errors("fn f(n: usize): u8 { let a: [n]u8 = .{}; 0 }"),
        ["`n` isn't known while compiling"]
    );
    assert_eq!(
        errors("fn f(x: u8): u8 { let mut T = u8; x }"),
        ["a `type` only exists while compiling, so it can't be kept in a variable"]
    );
    assert_eq!(
        errors("fn f(): u8 { let y = 1; y = 2; y }"),
        ["cannot assign twice to immutable variable `y`"]
    );
}

#[test]
fn mismatches() {
    assert_eq!(
        errors(
            "fn a(): u8 { let x: u16 = 5; x }\n\
             fn b(): u8 { 300 }\n\
             fn c(x: u32) { if x { } }\n\
             fn d(): bool { 1 + true }\n\
             fn e(s: &str) { let t: &mut str = s; }\n\
             fn f(c: bool): u8 { if c { 1 as u8 } else { true } }\n\
             fn g(): ! { }"
        ),
        [
            "mismatched types",
            "literal out of range for `u8`",
            "mismatched types",
            "mismatched types",
            "mismatched types",
            "`if` and `else` have incompatible types",
            "mismatched types",
        ]
    );
    // Implicit conversions: `&mut T` to `&T`, a reference to a raw pointer, and a pointer
    // to an array to one to a slice.
    assert_eq!(
        types(
            "fn f(a: &mut [4]u8): usize {\n\
                 let r: &[4]u8 = a;\n\
                 let p: *u8 = &a[0];\n\
                 let s: &[]u8 = r;\n\
                 s.len()\n\
             }"
        ),
        "\
fn f
    a: &mut [4]u8
    r: &[4]u8
    p: *u8
    s: &[]u8
"
    );
}

#[test]
fn places_and_mutability() {
    assert_eq!(
        errors(
            "struct P { x: i32 }\n\
             fn a(p: &P) { p.x = 3; }\n\
             fn b(p: P) { p.x = 3; }\n\
             fn c(p: P) { let r = &mut p; }\n\
             fn d(p: *u32) { p->* = 1; }\n\
             fn e() { 5 = 6; }\n\
             static G: u8 = 0;\n\
             const H: u8 = 0;\n\
             fn f() { G = 1; H = 2; }"
        ),
        [
            "cannot assign to data behind a `&` reference",
            "cannot assign to a part of `p`, as `p` is not declared as mutable",
            "cannot borrow `p` as mutable, as it is not declared as mutable",
            "cannot assign to data behind a read-only `*` pointer",
            "invalid left-hand side of assignment",
            "cannot assign to immutable static `G`",
            "cannot assign to `H`, a constant",
        ]
    );
    // A `let` without a value may get one later, `mut` or not.
    assert_eq!(
        types("fn f(): u8 { let x: u8; x = 2; x }"),
        "fn f\n    x: u8\n"
    );
}

#[test]
fn patterns() {
    assert_eq!(
        types(
            "enum Shape { Circle(u32), Rect { w: u32, h: u32 }, Empty }\n\
             fn area(s: &Shape): u32 {\n\
                 match s { .Circle(r) => 3 * *r * *r, .Rect { w, h } => *w * *h, .Empty => 0 }\n\
             }\n\
             fn ends(t: (u8, u16, u32)): u32 { let (a, .., c) = t; c }\n\
             fn copy(s: &Shape): u32 { if s is &.Circle(r) { r } else { 0 } }"
        ),
        "\
fn area
    s: &Shape
    r: &u32
    w: &u32
    h: &u32
fn ends
    t: (u8, u16, u32)
    a: u8
    c: u32
fn copy
    s: &Shape
    r: u32
"
    );
    assert_eq!(
        errors(
            "struct P { x: u8, y: u8 }\n\
             fn a(p: P): u8 { let P { x } = p; x }\n\
             fn b(t: (u8, u8)): u8 { let (a, b, c) = t; a }\n\
             fn c(x: u8): u8 { match x { 300 => 1, _ => 0 } }\n\
             fn d(x: u8): u8 { match x { true => 1, _ => 0 } }"
        ),
        [
            "pattern does not mention `y`",
            "this pattern has 3 fields, but the tuple has 2",
            "literal out of range for `u8`",
            "mismatched types",
        ]
    );
}

#[test]
fn methods_and_generic_instances() {
    let src = "\
struct Sq { s: u32 }
impl Sq {
    fn new(s: u32): Sq { Sq { s } }
    fn grow(&mut self, by: u32) { self.s += by; }
    fn area(&self): u32 { self.s * self.s }
}
fn big<T>(a: T, b: T): T { if a > b { a } else { b } }
fn zeroed(const T: type): T { 0 }
fn first<T, const N: usize>(a: [N]T): T { a[0] }
";
    assert_eq!(
        types(&format!(
            "{src}fn main(): u32 {{\n\
                 let mut q = Sq.new(3);\n\
                 q.grow(1);\n\
                 let m = big(3 as u8, 4);\n\
                 let z = zeroed(u16);\n\
                 let f = first(.{{ 1 as i8, 2 }});\n\
                 q.area()\n\
             }}"
        )),
        "\
fn main
    q: Sq
    m: u8
    z: u16
    f: i8
fn new
    s: u32
fn grow
    self: &mut Sq
    by: u32
fn area
    self: &Sq
fn big.<u8>
    const T: type = u8
    a: u8
    b: u8
fn zeroed.<u16>
    const T: type = u16
fn first.<i8, 2>
    const T: type = i8
    const N: usize = 2
    a: [2]i8
"
    );
    // The type wanted of the result can decide a `<..>` parameter too.
    assert_eq!(
        types("fn zero<T>(): T { 0 }\nfn f(): u32 { let x: u32 = zero(); x }"),
        "fn f\n    x: u32\nfn zero.<u32>\n    const T: type = u32\n"
    );
    // `grow` takes `&mut self`, so `q` must be `mut`.
    assert_eq!(
        errors(&format!("{src}fn f() {{ let q = Sq.new(1); q.grow(2); }}")),
        ["cannot borrow `q` as mutable, as it is not declared as mutable"]
    );
    assert_eq!(
        errors(&format!("{src}fn f(x: u32) {{ x.nope(); }}")),
        ["no method named `nope` found for `u32`"]
    );
    // A mistake only some instances have is reported for the instance, noting its use.
    let (_, diags) = check_types(&format!(
        "{src}struct S {{ x: u8 }}\nfn f() {{ let s = big(S {{ x: 1 }}, S {{ x: 2 }}); }}"
    ));
    let diag = diags
        .iter()
        .find(|d| d.level == crate::diagnostics::Level::Error)
        .expect("an error");
    assert_eq!(
        diag.msg,
        "binary operation `>` cannot be applied to type `S`"
    );
    assert!(
        diag.children
            .iter()
            .any(|c| c.msg == "in `big.<S>`, used here"),
        "{:#?}",
        diag.children
    );
}

const SHAPES: &str = "\
enum Opt { Some(u8), None }
enum Never {}
enum Dir { N, E, S, W, Up, Down }
enum Shape { Circle(u32), Rect { w: u32, h: u32 }, Empty }
struct P { x: u8, y: bool }
";

#[test]
fn exhaustive_matches() {
    let src = format!(
        "{SHAPES}\
         fn a(o: &&Opt): u8 {{ match o {{ .Some(n) => *n, .None => 0 }} }}\n\
         fn b(n: Never): u32 {{ match n {{}} }}\n\
         fn c(b: bool): u32 {{ match b {{ true => 1, false => 0 }} }}\n\
         fn d(p: P): u8 {{ match p {{ P {{ y: true, .. }} => 0, P {{ x, y: false }} => x }} }}\n\
         fn e(o: Opt): u8 {{ match o {{ .Some(0 | 1) => 0, .Some(2..) => 1, .None => 2 }} }}\n\
         fn f(): u8 {{ match 3 {{ 0 => 0, _ => 1 }} }}\n\
         fn g(n: u64): u8 {{ match n {{ 0 => 0, 1..=0xFFFF_FFFF_FFFF_FFFF => 1 }} }}\n\
         fn h(n: u8): u8 {{ match n {{ 0..=127 => 0, 128..=255 => 1 }} }}\n\
         fn i(n: i8): u8 {{ match n {{ ..=-1 => 0, 0 => 1, 1.. => 2 }} }}\n\
         fn j(t: (bool, bool)): u8 {{ match t {{ (true, _) => 0, (_, true) => 1, (false, false) => 2 }} }}\n\
         fn k(t: (u8, Opt)) {{ let (x, y) = t; }}\n"
    );
    let (_, diags) = check_types(&src);
    let diags: Vec<_> = diags
        .iter()
        .filter(|d| d.msg != "unused variable: `x`" && d.msg != "unused variable: `y`")
        .collect();
    assert!(diags.is_empty(), "{diags:#?}");
}

#[test]
fn missing_patterns() {
    let errors = |body: &str| errors(&format!("{SHAPES}{body}"));
    assert_eq!(
        errors("fn f(s: Shape): u32 { match s { .Circle(r) => r, .Empty => 0 } }"),
        ["non-exhaustive patterns: `.Rect { .. }` not covered"]
    );
    assert_eq!(
        errors(
            "fn f(s: Shape): u32 { match s { .Rect { w: 0, .. } => 0, .Circle(_) | .Empty => 1 } }"
        ),
        ["non-exhaustive patterns: `.Rect { w: 1.., .. }` not covered"]
    );
    assert_eq!(
        errors("fn f(n: u8): u32 { match n { 0 => 0, 1..=9 => 1, 200.. => 2 } }"),
        ["non-exhaustive patterns: `10..=199` not covered"]
    );
    assert_eq!(
        errors("fn f(n: i32): u32 { match n { 0.. => 0 } }"),
        ["non-exhaustive patterns: `..=-1` not covered"]
    );
    assert_eq!(
        errors(
            "fn f(x: bool, y: bool): u32 { match (x, y) { (true, true) => 0, (false, _) => 1 } }"
        ),
        ["non-exhaustive patterns: `(true, false)` not covered"]
    );
    assert_eq!(
        errors("fn f(o: &Opt): u8 { match o { .Some(0) => 0, .None => 1 } }"),
        ["non-exhaustive patterns: `&.Some(1..)` not covered"]
    );
    assert_eq!(
        errors("fn f(c: char): u32 { match c { '\\0'..='z' => 0 } }"),
        [
            "non-exhaustive patterns: `'{'..='\\u{d7ff}'` and `'\\u{e000}'..='\\u{10ffff}'` not covered"
        ]
    );
    assert_eq!(
        errors("fn f(s: &str): u32 { match s { \"hi\" => 0 } }"),
        ["non-exhaustive patterns: `_` not covered"]
    );
    // A guard may not match, so its arm doesn't count.
    assert_eq!(
        errors("fn f(o: Opt): u8 { match o { .Some(n) if n > 3 => n, .None => 0 } }"),
        ["non-exhaustive patterns: `.Some(_)` not covered"]
    );
    assert_eq!(
        errors("fn f(d: Dir): u8 { match d { .N => 0, .W => 1 } }"),
        ["non-exhaustive patterns: `.E`, `.S`, `.Up` and more not covered"]
    );
    assert_eq!(
        errors("fn f(o: Opt): u8 { match o {} }"),
        ["non-exhaustive patterns: `.Some(_)` and `.None` not covered"]
    );
}

#[test]
fn refutable_patterns() {
    let errors = |body: &str| errors(&format!("{SHAPES}{body}"));
    assert_eq!(
        errors("fn f(o: Opt) { let .Some(_) = o; }"),
        ["refutable pattern in `let`: `.None` not covered"]
    );
    assert_eq!(
        errors("fn f(a: [2](u8, Opt)) { for (_, .None) in a {} }"),
        ["refutable pattern in `for` loop: `(_, .Some(_))` not covered"]
    );
    assert_eq!(
        errors("fn f((0, _): (u8, u8)) {}"),
        ["refutable pattern in function parameter: `(1.., _)` not covered"]
    );
}

#[test]
fn unreachable_patterns() {
    let warnings = |body: &str| warnings(&format!("{SHAPES}{body}"));
    assert_eq!(
        warnings("fn f(o: Opt): u8 { match o { .Some(_) => 0, .None => 1, .Some(3) => 2 } }"),
        ["unreachable pattern"]
    );
    assert_eq!(
        warnings("fn f(n: u8): u8 { match n { 0..=100 => 0, 50..=60 => 1, _ => 2 } }"),
        ["unreachable pattern"]
    );
    assert_eq!(
        warnings("fn f(o: Opt): u8 { match o { .Some(1) | .Some(1) => 0, _ => 1 } }"),
        ["unreachable pattern"]
    );
    // A name matches the constant of that name, as in Rust; one that names no constant
    // binds, which here is likely a misspelling.
    assert!(
        warnings("const LIMIT: u8 = 10;\nfn f(n: u8): u8 { match n { LIMIT => 0, _ => 1 } }")
            .is_empty()
    );
    let (_, diags) = check_types(&format!(
        "{SHAPES}const LIMIT: u8 = 10;\nfn f(n: u8): u8 {{ match n {{ LIMT => 0, _ => 1 }} }}"
    ));
    let msgs: Vec<&str> = diags.iter().map(|d| d.msg.as_str()).collect();
    assert_eq!(
        msgs,
        [
            "`LIMT` binds a new variable, which matches anything",
            "unused variable: `LIMT`",
            "unreachable pattern"
        ]
    );
    let diag = diags
        .iter()
        .find(|d| d.msg == "unreachable pattern")
        .expect("a warning");
    assert_eq!(
        diag.spans[1].label.as_deref(),
        Some("`LIMT` matches every value")
    );
    assert!(
        diag.children[1]
            .msg
            .starts_with("if it's meant to be a constant"),
        "{diag:#?}"
    );
    // In an or-pattern too.
    types("const EOF: char = '\\0';\nfn f(c: char): bool { c is '\\n' | EOF }");
    // An arm with a guard covers nothing, so the one after it can be reached.
    assert!(warnings("fn f(n: u8): u8 { match n { _ if n > 3 => 0, 5 => 1, _ => 2 } }").is_empty());
    // Once, though `f` is checked for each type it's called with.
    assert_eq!(
        warnings(
            "fn f<T>(_x: T, n: u8): u8 { match n { _ => 0, 1 => 1 } }\n\
             fn main() { f(1 as u8, 0); f(true, 0); }"
        ),
        ["unreachable pattern"]
    );
}

#[test]
fn functions_coerce_to_pointers_with_the_same_signature() {
    types(
        "extern \"C\" { fn putchar(c: i32): i32; }\n\
         fn id<T>(x: T): T { x }\n\
         fn f(): u8 { let p: fn(u8): u8 = id.<u8>; let q = id.<u8> as fn(u8): u8; let c: extern \"C\" fn(i32): i32 = putchar; c(0); p(1) + q(2) }",
    );
    // A global has the type written, not its value's (the function).
    types(
        "fn one(): u8 { 1 }\nfn two(): u8 { 2 }\nstatic mut OP: fn(): u8 = one;\nfn f(): u8 { OP = two; OP() }",
    );
    assert_eq!(
        errors(
            "extern \"C\" { fn putchar(c: i32): i32; }\n\
             fn one(): u8 { 1 }\nfn id<T>(x: T): T { x }\n\
             fn f() { let _a: fn(): u16 = one; let _b: fn(i32): i32 = putchar; let _c: fn(u8): u8 = id; let _d = one as fn(): u16; }"
        ),
        [
            "mismatched types",
            "mismatched types",
            "mismatched types",
            "non-primitive cast: `fn one` as `fn(): u16`",
        ]
    );
}

#[test]
fn fieldless_enums_cast_to_integers() {
    types("enum E: i8 { A = -1, B } fn f(): u8 { let e = E.A; e as u8 + E.B as u8 }");
    assert_eq!(
        errors(
            "enum F { A(u8), B }\n\
             enum D { A } impl Drop for D { fn drop(&mut self) {} }\n\
             struct S {}\n\
             fn f() { let _a = F.B as u8; let _b = D.A as u8; let _c = S {} as u8; }"
        ),
        [
            "non-primitive cast: `F` as `u8`",
            "non-primitive cast: `D` as `u8`",
            "non-primitive cast: `S` as `u8`",
        ]
    );
}

#[test]
fn strings_cast_to_their_bytes() {
    types(
        "fn f(s: &str, m: &mut str): usize { let a = s as &[]u8; let b = m as &[]u8; a.len() + b.len() }",
    );
    // Not writably: the bytes could stop being UTF-8.
    assert_eq!(
        errors("fn f(m: &mut str) { let _a = m as &mut []u8; let _b = m as &[]u16; }"),
        [
            "non-primitive cast: `&mut str` as `&mut []u8`",
            "non-primitive cast: `&mut str` as `&[]u16`"
        ]
    );
}

#[test]
fn pattern_types() {
    // Out freely; arithmetic in the base type; matches use the pattern's values.
    types(
        "fn f(x: u32 is 1..=10): u32 { let y: u32 = x; y + x * 2 }\n\
         fn g(x: u8 is 3..=4): u8 is 1..=9 { x }\n\
         fn h(x: i8 is -1..=1): u8 { match x { -1 => 0, 0 => 1, 1 => 2 } }\n\
         fn k(x: u32): u32 is 1..=10 { (x % 10 + 1) as (u32 is 1..=10) }\n\
         fn r(x: &(u8 is 1..=2)): &u8 { x }",
    );
    assert_eq!(
        errors(
            "fn a(x: u32): u32 is 1..=10 { x }\n\
             fn b(x: u32 is 1..=10): u32 is 1..=10 { x + 1 }\n\
             fn c(x: u8 is 1..=9): u8 is 3..=4 { x }\n\
             fn d(mut x: u32 is 1..=10) { x += 1; }\n\
             fn e(x: u32 is 1..=10): u32 { match x { 1..=5 => 0 } }\n\
             fn f(x: &mut (u8 is 1..=2)) { let _r: &mut u8 = x; }"
        ),
        [
            "mismatched types",
            "mismatched types",
            "mismatched types",
            "`+=` can't change a `u32 is 1..=10` in place",
            "non-exhaustive patterns: `6..` not covered",
            "mismatched types",
        ]
    );
}

#[test]
fn fields_and_methods_are_private_by_default() {
    let m = "mod m {\n\
                 pub struct S { pub a: u8, b: u8, pub(@super) c: u8, f: fn(): u8 }\n\
                 pub struct T(pub u8, u8);\n\
                 pub struct U(pub u8);\n\
                 impl S {\n\
                     pub fn make(f: fn(): u8): S { S { a: 1, b: 2, c: 3, f } }\n\
                     pub fn get_b(&self): u8 { self.b }\n\
                     fn hidden(&self): u8 { self.b }\n\
                     pub(@root) fn rooted(&self): u8 { self.hidden() + (self.f)() }\n\
                 }\n\
                 pub mod inner { fn peek(s: @super.S): u8 { s.b + s.hidden() } }\n\
             }\n";
    // What's visible works, inside the module and out; `c` is visible in `m`'s parent.
    types(
        &(m.to_string()
            + "fn ok(s: m.S, f: fn(): u8): u8 { let x = s.a + s.c + s.get_b() + s.rooted() + m.S.make(f).a;\n\
           let u = m.U(1); let m.U(y) = u; let m.S { a, .. } = s; x + y + a }"),
    );
    assert_eq!(
        errors(
            &(m.to_string()
                + "fn bad(s: m.S, t: m.T) {\n\
                   s.b; s.hidden(); s.f();\n\
                   m.S { a: 1, b: 2, c: 3, f: s.f };\n\
                   let m.S { b, .. } = s;\n\
                   m.T(1, 2);\n\
                   let m.T(_, _) = t;\n\
               }")
        ),
        [
            "field `b` of `m.S` is private",
            "method `hidden` of `m.S` is private",
            "field `f` of `m.S` is private",
            "field `b` of `m.S` is private",
            "field `f` of `m.S` is private",
            "field `f` of `m.S` is private",
            "field `b` of `m.S` is private",
            "field `1` of `m.T` is private",
            "field `1` of `m.T` is private",
        ]
    );
}

#[test]
fn generic_modules_are_checked_per_instance() {
    assert_eq!(
        types(
            "fn Ring(const T: type, const N: usize): module {\n\
                 mod {\n\
                     pub struct Buf { pub data: [N]T, pub len: usize }\n\
                     impl Buf {\n\
                         pub fn push(&mut self, x: T) { self.data[self.len] = x; self.len += 1; }\n\
                     }\n\
                 }\n\
             }\n\
             fn main() {\n\
                 let B = Ring(u8, 4).Buf;\n\
                 let mut b = B { data: .{ 0; 4 }, len: 0 };\n\
                 b.push(7);\n\
             }"
        ),
        "\
fn main
    const B: type = Ring(u8, 4).Buf
    b: Ring(u8, 4).Buf
fn push(T = u8, N = 4)
    const T: type = u8
    const N: usize = 4
    self: &mut Ring(u8, 4).Buf
    x: u8
"
    );
}

#[test]
fn impls_are_checked_against_their_trait() {
    types(
        "trait T { const N: u8; fn f(&self, x: u8): Self; fn d(&self) {} }\n\
         struct A {}\n\
         impl T for A { const N: u8 = 1; fn f(&self, x: u8): A { A {} } }",
    );
    assert_eq!(
        errors(
            "trait T { const N: u8; fn f(&self): u8; fn g(&mut self); x: u8; }\n\
             struct A { y: u8 }\n\
             impl T for A { fn N(&self): u8 { 1 } const f: u8 = 2; fn g(&self) {} fn h(&self) {} x = self.y; }\n\
             struct B {}\n\
             impl T for B { const N: u16 = 1; fn f(&self, z: u8): u8 { z } fn g(&mut self) {} }\n\
             struct C {}\n\
             impl T for C { const N: u8 = 1; fn f(&self): C { C {} } fn g(&mut self) {} x = self; }"
        ),
        [
            "`N` is a method here, but an associated constant in trait `T`",
            "`f` is an associated constant here, but a method in trait `T`",
            "method `g` has an incompatible type for trait",
            "method `h` is not a member of trait `T`",
            "implemented const `N` has an incompatible type for trait",
            "method `f` has 2 parameters but the declaration in trait `T` has 1",
            "not all trait items implemented, missing: `x`",
            "method `f` has an incompatible type for trait",
            "trait field `x` is mapped to a field of the wrong type",
        ]
    );
    // A generic impl's items are checked by name.
    assert_eq!(
        errors(
            "trait T { fn f(&self); }\nstruct W<X> { x: X }\nimpl<X> T for W<X> { fn f(&self) {} fn g(&self) {} }"
        ),
        ["method `g` is not a member of trait `T`"]
    );
}

#[test]
fn impls_need_supertraits_and_mustnt_overlap() {
    types("trait Base {}\ntrait Sub: Base {}\nstruct A {}\nimpl Base for A {}\nimpl Sub for A {}");
    assert_eq!(
        errors(
            "trait Base {}\ntrait Sub: Base {}\ntrait Show {}\n\
             struct A {}\nimpl Sub for A {}\n\
             impl Show for A {}\nimpl Show for A {}\n\
             struct W<X> { x: X }\nimpl<X> Show for W<X> {}\nimpl Show for W<u8> {}\n\
             impl A { fn f(&self) {} }\nimpl A { fn f(&self) {} }"
        ),
        [
            "the trait bound `A: Base` is not satisfied",
            "conflicting implementations of trait `Show` for type `A`",
            "duplicate definitions with name `f`",
            "conflicting implementations of trait `Show` for type `W.<u8>`",
        ]
    );
}

#[test]
fn default_methods_are_checked_for_each_type() {
    // Even if nothing calls it, for each impl that leaves it out.
    let diags = check_types(
        "trait Show { fn show(&self): i32; fn bad(&self): i32 { self.x } }\n\
         struct A { x: i32 }\nimpl Show for A { fn show(&self): i32 { 1 } }\n\
         struct B {}\nimpl Show for B { fn show(&self): i32 { 1 } }\n\
         struct C {}\nimpl Show for C { fn show(&self): i32 { 1 } fn bad(&self): i32 { 2 } }",
    )
    .1;
    let errors: Vec<_> = diags
        .iter()
        .filter(|d| d.level == crate::diagnostics::Level::Error)
        .collect();
    assert_eq!(errors.len(), 1, "{diags:#?}");
    assert_eq!(errors[0].msg, "no field `x` on type `B`");
    assert!(
        format!("{:?}", errors[0]).contains("in `Show.bad(Self = B)`, used here"),
        "{:#?}",
        errors[0]
    );
}

const ASSOC_TRAIT: &str = "trait Small {}\nimpl Small for u8 {}\nimpl Small for u16 {}\n\
     trait It {\n\
         const Item: type where Item: Small, @sizeof(Item) <= 2;\n\
         const N: usize where N > 0 = 3;\n\
         fn get(&self): Self.Item;\n\
     }\n\
     struct W<T> { t: T }\n";

#[test]
fn associated_types_are_constants_of_type_type() {
    // From an impl, a generic impl, and a default; in signatures through `Self` and a
    // parameter.
    let src = format!(
        "{ASSOC_TRAIT}\
         struct A {{}}\nimpl It for A {{ const Item: type = u8; fn get(&self): u8 {{ 7 }} }}\n\
         impl<T> It for W<T> {{ const Item: type = T; const N: usize = 1; fn get(&self): T {{ self.t }} }}\n\
         fn first<T: It>(t: T): T.Item {{ t.get() }}\n\
         fn n<T: It>(): usize {{ T.N }}\n\
         fn f(): u16 {{ let a: u8 = first(A {{}}); let w: u16 = first(W {{ t: 9 as u16 }}); a as u16 + w + (n.<A>() + n.<W<u8>>()) as u16 }}"
    );
    types(&src);
    // In an impl of a trait, the type can be left to the trait's item.
    types(
        "trait It { const Item: type; const N: usize; }\nstruct A {}\n\
         impl It for A { const Item = u8; const N = 300; }\n\
         fn f(): usize { let x: A.Item = 7; x as usize + A.N }",
    );
    // Each value against its trait's `where`: an impl's, a generic one's where it's used.
    let src = format!(
        "{ASSOC_TRAIT}\
         struct A {{}}\nimpl It for A {{ const Item: type = u64; const N: usize = 0; fn get(&self): u64 {{ 0 }} }}\n\
         impl<T> It for W<T> {{ const Item: type = T; fn get(&self): T {{ self.t }} }}\n\
         fn n<T: It>(): usize {{ T.N }}\n\
         fn f(): usize {{ n.<W<u32>>() }}"
    );
    assert_eq!(
        errors(&src),
        [
            "`Item` doesn't meet the `where` clause of `It.Item`",
            "`N` doesn't meet the `where` clause of `It.N`",
            "`Item` doesn't meet the `where` clause of `It.Item`",
        ]
    );
}

#[test]
fn generic_traits_pick_impls_by_argument_types() {
    assert_eq!(
        errors(
            "trait Conv<T> { fn conv(t: T): Self; }\nstruct A {}\n\
             impl Conv<u8> for A { fn conv(_t: u8): A { A {} } }\n\
             impl Conv<u16> for A { fn conv(_t: u16): A { A {} } }\n\
             impl Conv for u8 { fn conv(t: u8): u8 { t } }\n\
             fn f() { let _a = A.conv(3); let _b = A.conv(true); let _c: A = Conv.conv(3); let _d = Conv.<u8>.conv(3); }"
        ),
        [
            "missing 1 `<..>` parameter for `Conv`",
            "can't tell which impl of `Conv` for `A` this `conv` is from",
            "no impl of `Conv` for `A` has a `conv` that takes `(bool)`",
            "can't tell which impl of `Conv` for `A` this `conv` is from",
            "can't tell which type's `conv` this calls",
        ]
    );
}

#[test]
fn operators_call_their_traits() {
    assert_eq!(
        errors(
            "use core.ops.{Add, AddAssign, Mul};\nstruct V { x: i32 }\n\
             impl Add for V { const Output = V; fn add(self, rhs: V): V { V { x: self.x + rhs.x } } }\n\
             impl Mul<i32> for V { const Output = V; fn mul(self, k: i32): V { V { x: self.x * k } } }\n\
             impl Mul<i64> for V { const Output = V; fn mul(self, _k: i64): V { V { x: self.x } } }\n\
             impl AddAssign for V { fn add_assign(&mut self, rhs: V) { self.x += rhs.x; } }\n\
             impl Add for i32 { const Output = i32; fn add(self, _rhs: i32): i32 { self } }\n\
             fn main() {\n\
                 let a = V { x: 1 };\n\
                 let _b = a - V { x: 2 };\n\
                 let _c = V { x: 1 } * true;\n\
                 let _d = V { x: 1 } * 3;\n\
                 let _e = !V { x: 1 };\n\
                 let f = V { x: 1 };\n\
                 f += V { x: 2 };\n\
                 let mut g = V { x: 1 };\n\
                 g -= V { x: 1 };\n\
                 g += 5;\n\
             }"
        ),
        [
            "conflicting implementations of trait `core.ops.Add.<i32>` for type `i32`",
            "binary operation `-` cannot be applied to type `V`",
            "no impl of `Mul` for `V` has a `mul` that takes `(bool)`",
            "can't tell which impl of `Mul` for `V` this `mul` is from",
            "cannot apply unary operator `!` to type `V`",
            "cannot borrow `f` as mutable, as it is not declared as mutable",
            "binary assignment operation `-=` cannot be applied to type `V`",
            "mismatched types",
        ]
    );
}

#[test]
fn changing_through_deref_needs_deref_mut() {
    assert_eq!(
        errors(
            "use core.ops.{Deref, DerefMut};\nstruct Inner { n: i32 }\n\
             impl Inner { fn bump(&mut self) { self.n += 1; } }\n\
             struct S<T> { value: T }\n\
             impl<T> Deref for S<T> { const Target = T; fn deref(&self): &T { &self.value } }\n\
             impl<T> DerefMut for S<T> { fn deref_mut(&mut self): &mut T { &mut self.value } }\n\
             struct Ro { i: Inner }\n\
             impl Deref for Ro { const Target = Inner; fn deref(&self): &Inner { &self.i } }\n\
             fn main() {\n\
                 let s = S { value: Inner { n: 1 } };\n\
                 s.n = 2;\n\
                 let mut ro = Ro { i: Inner { n: 1 } };\n\
                 ro.bump();\n\
                 ro.n = 4;\n\
                 let _m = &mut ro.n;\n\
                 let mut t = S { value: Inner { n: 1 } };\n\
                 let r = &t;\n\
                 r.n = 3;\n\
                 *t = Inner { n: 0 };\n\
                 let _q = ro.nope;\n\
                 let _i = *5;\n\
             }"
        ),
        [
            "cannot borrow `s` as mutable, as it is not declared as mutable",
            "cannot borrow data in dereference of `Ro` as mutable",
            "cannot assign to data in dereference of `Ro`",
            "cannot borrow data in dereference of `Ro` as mutable",
            "cannot assign to data behind a `&` reference",
            "no field `nope` on type `Ro`",
            "type `{integer}` cannot be dereferenced",
        ]
    );
}

#[test]
fn dyn_calls_only_methods_with_slots() {
    assert_eq!(
        errors(
            "trait Shape {\n\
                 fn area(&self): u32;\n\
                 fn same(&self, other: &Self): bool;\n\
                 fn pick<T>(&self, x: T): T;\n\
                 fn eat(self): u32;\n\
                 fn show<T>(&self, x: T): u32 { self.area() }\n\
             }\n\
             struct Sq {}\n\
             impl Shape for Sq {\n\
                 fn area(&self): u32 { 1 }\n\
                 fn same(&self, _other: &Self): bool { true }\n\
                 fn pick<T>(&self, x: T): T { x }\n\
                 fn eat(self): u32 { 0 }\n\
             }\n\
             struct NotShape {}\n\
             fn main() {\n\
                 let s = Sq {};\n\
                 let d: &dyn Shape = &s;\n\
                 d.area();\n\
                 d.show(1);\n\
                 d.same(d);\n\
                 d.pick(1);\n\
                 let n = NotShape {};\n\
                 let _e: &dyn Shape = &n;\n\
                 let _f = &n as *dyn Shape;\n\
                 let _m: &mut dyn Shape = d;\n\
             }"
        ),
        [
            "`same` can't be called on a `dyn Shape`",
            "`pick` can't be called on a `dyn Shape`",
            "the trait bound `NotShape: Shape` is not satisfied",
            "the trait bound `NotShape: Shape` is not satisfied",
            "mismatched types",
        ]
    );
}

#[test]
fn dyn_becomes_only_a_supertraits_dyn() {
    assert_eq!(
        errors(
            "trait Named { fn id(&self): u32; }\n\
             trait Pet: Named { fn id(&self): u32; }\n\
             trait Other {}\n\
             struct Dog {}\n\
             impl Named for Dog { fn id(&self): u32 { 1 } }\n\
             impl Pet for Dog { fn id(&self): u32 { 2 } }\n\
             fn main() {\n\
                 let d = Dog {};\n\
                 let n: &dyn Named = &d;\n\
                 let _p: &dyn Pet = n;\n\
                 let _q = n as *dyn Pet;\n\
                 let _r = n as *[]u8;\n\
                 let _o: &dyn Other = n;\n\
                 let p: &dyn Pet = &d;\n\
                 let _n: &dyn Named = p;\n\
                 p.id();\n\
                 Named.id(p);\n\
             }"
        ),
        [
            "mismatched types",
            "non-primitive cast: `&dyn Named` as `*dyn Pet`",
            "non-primitive cast: `&dyn Named` as `*[]u8`",
            "mismatched types",
            "multiple applicable items in scope",
        ]
    );
}

#[test]
fn dyn_queries_are_checked() {
    assert_eq!(
        errors(
            "trait Device { fn id(&self): u32; }\n\
             #[queryable] trait Irq { fn irq(&self): u32; }\n\
             #[queryable] trait Gen<T> { fn get(&self): T; }\n\
             #[queryable] struct NotATrait {}\n\
             #[queryable] trait Src { const Item: type; const N: u32; }\n\
             struct Nic {}\n\
             impl Device for Nic { fn id(&self): u32 { 1 } }\n\
             struct Uart {}\n\
             fn a(d: &dyn Device, n: &Nic, s: &dyn Src<Item = u8>) {\n\
                 let _a = @downcast(Uart, d);\n\
                 let _b = @downcast(dyn Irq, d);\n\
                 let _c = @dyn_cast(Nic, d);\n\
                 let _d = @dyn_cast(dyn Device, d);\n\
                 let _e = @downcast(Nic, n);\n\
                 let _f = @dyn_cast(dyn Src<Item = u8, N = 3>, s);\n\
                 let _g: Option<*Nic> = @downcast(Nic, d as *dyn Device);\n\
                 let _h: Option<&dyn Src<Item = u8>> = @dyn_cast(dyn Src<Item = u8>, d);\n\
             }\n\
             fn main() {}"
        ),
        [
            "`#[queryable]` trait `Gen` has `<..>` parameters",
            "only a trait can be `#[queryable]`",
            "`Uart` doesn't implement `Device`",
            "`@downcast` gives a pointer to a type, not to `dyn Irq`",
            "`@dyn_cast` gives a pointer to a `dyn`, not to `Nic`",
            "`@dyn_cast` can't look for `Device`, which isn't `#[queryable]`",
            "`@downcast` takes a pointer to a `dyn`, not `&Nic`",
            "`@dyn_cast` can't check what `N` is",
        ]
    );
}

#[test]
fn trait_members_are_checked() {
    assert_eq!(
        errors(
            "use core.iter.Iterator;\n\
             trait Device { const ID: u32; const KIND: type; irq: u32; }\n\
             trait Pci: Device {}\n\
             struct Nic { irq: u32, wide: u64 }\n\
             impl Device for Nic { const ID: u32 = 1; const KIND = u8; irq = self.irq; }\n\
             impl Pci for Nic {}\n\
             struct Bad { irq: u64 }\n\
             impl Device for Bad { const ID: u32 = 2; const KIND = u8; irq = self.irq; }\n\
             struct Far { irq: u32 }\n\
             impl Device for Far { const ID: u32 = 3; const KIND = u8; irq = 5; }\n\
             fn a(d: &mut dyn Device<KIND = u8>) { d.ID = 3; }\n\
             fn b(mut n: Nic) { let _r = &mut n.ID; }\n\
             fn c(_p: &dyn Pci) {}\n\
             fn d(_p: &dyn Pci<Size = u8>) {}\n\
             fn e(_p: &dyn Pci<KIND = u8, KIND = u8>) {}\n\
             fn f(p: &dyn Pci<KIND = u8>) { let _d: &dyn Device<KIND = u16> = p; }\n\
             fn g(it: &mut dyn Iterator<Item = u8>) { let _w: &mut dyn Iterator<Item = u16> = it; }\n\
             fn main() {}"
        ),
        [
            "trait field `irq` is mapped to a field of the wrong type",
            "a trait field must be mapped to a field of `self`",
            "cannot assign to `ID`, an associated constant",
            "cannot borrow `ID` as mutable, as it's an associated constant",
            "`dyn Pci` must say what `KIND` is",
            "associated constant `Size` not found for `Pci`",
            "the value of `KIND` is already given",
            "mismatched types",
            "mismatched types",
        ]
    );
}

#[test]
fn parameters_have_defaults() {
    // `T.Output` is the bound's, though `V` has two.
    types(
        "use core.ops.{Add, Neg};\nstruct V { x: i32 }\n\
         impl Add for V { const Output = V; fn add(self, rhs: V): V { V { x: self.x + rhs.x } } }\n\
         impl Neg for V { const Output = i32; fn neg(self): i32 { -self.x } }\n\
         fn sum<T>(a: T, b: T): T.Output where T: Add { a + b }\n\
         struct P<A, B = A> { a: A, b: B }\n\
         fn f(): V { let _p: P<u8> = P { a: 1, b: 2 }; sum(V { x: 1 }, V { x: 2 }) }",
    );
    // Only those left out with defaults are filled in.
    assert_eq!(
        errors("trait Tr<A, B = A> {}\nstruct S {}\nimpl Tr for S {}"),
        ["missing 2 `<..>` parameters for `Tr`"]
    );
}

#[test]
fn methods_of_two_traits_are_ambiguous() {
    // An inherent method comes before a trait's.
    types(
        "trait P { fn f(&self): i32; }\nstruct B {}\n\
         impl B { fn f(&self): i32 { 3 } }\nimpl P for B { fn f(&self): i32 { 4 } }\n\
         fn g(b: B): i32 { b.f() + P.f(&b) }",
    );
    assert_eq!(
        errors(
            "trait P { fn f(&self): i32; }\ntrait Q { fn f(&self): i32; }\nstruct A {}\n\
             impl P for A { fn f(&self): i32 { 1 } }\nimpl Q for A { fn f(&self): i32 { 2 } }\n\
             fn g(a: A): i32 { a.f() + P.f(&a) + Q.f(&a) }"
        ),
        ["multiple applicable items in scope"]
    );
}

#[test]
fn methods_are_called_through_their_trait() {
    types(
        "trait P { fn f(&self): i32; fn make(): Self; }\n\
         struct A { x: i32 }\n\
         impl P for A { fn f(&self): i32 { self.x } fn make(): A { A { x: 40 } } }\n\
         fn get<T: P>(t: &T): i32 { P.f(t) }\n\
         fn g(): i32 { let a: A = P.make(); P.f(&a) + get(&a) }",
    );
    assert_eq!(
        errors(
            "trait P { fn f(&self): i32; fn make(): Self; }\nstruct A {}\n\
             impl P for A { fn f(&self): i32 { 1 } fn make(): A { A {} } }\nstruct B {}\n\
             fn g() { let a = A {}; P.g(&a); P.f(a); P.f(&B {}); let _x = P.make(); }"
        ),
        [
            "cannot find method `g` in trait `P`",
            "mismatched types",
            "the trait bound `B: P` is not satisfied",
            "can't tell which type's `make` this calls",
        ]
    );
}

#[test]
fn question_mark_errors() {
    let prelude = crate::eval::tests::TRY_PRELUDE;
    // About the `?`, not the traits it's lowered to; `x?` on an `i32` is reported once.
    assert_eq!(
        errors(&format!(
            "{prelude}\
fn bad(x: u32): Res.<u32, bool> {{ .Ok(half(x)?) }}
fn not_try(x: u32): Res.<u32, u8> {{ .Ok(x?) }}
fn wrong_ret(x: u32): u32 {{ half(x)? }}"
        )),
        [
            "`?` can't return `Res.<!, u8>` from a function returning `Res.<u32, bool>`",
            "`?` can't be used on `u32`",
            "`?` can't return `Res.<!, u8>` from a function returning `u32`",
        ]
    );
}

#[test]
fn impl_parameters_from_the_trait() {
    // `T` is only in the trait: the impl of `Conv<Wrap<u8>>` is found by matching it.
    assert_eq!(
        errors(
            "struct Wrap<T> { t: T }
             trait Conv<X> { fn conv(x: X): Self; }
             impl<T> Conv<Wrap<T>> for u32 { fn conv(x: Wrap<T>): u32 { 7 } }
             fn needs<C: Conv<Wrap<u8>>>(c: C): C { c }
             fn f(): u32 { let a: u32 = Conv.conv(Wrap { t: 1 as u8 }); needs(a) }"
        ),
        Vec::<String>::new()
    );
    // In neither its type nor its trait, it's reported with the impl, even unused.
    assert_eq!(
        errors("struct S {}\ntrait Tr {}\nimpl<T> Tr for S {}"),
        ["the impl's parameter `T` isn't in its type or trait"]
    );
}

#[test]
fn patterns_on_unions() {
    assert_eq!(
        errors(
            "enum IoError { Timeout, Bad(u32) }
             enum ParseError { Eof, Bad(u8) }
             fn a(e: IoError | ParseError): u32 { match e { .Bad(_) => 1, _ => 2 } }
             fn b(e: IoError | u8): u32 { match e { 'x' => 1, _ => 2 } }
             fn c(e: u16 | u8): u32 { match e { 5 => 1, _ => 2 } }
             fn d(e: IoError | ParseError | u8): u32 { match e { .Timeout => 1, .Eof => 2 } }
             fn f(e: IoError | ParseError | u8): u32 { match e { IoError => 1, ParseError.Bad(_) => 2, 0..=200 => 3 } }
             fn g(e: IoError | u8): u32 { match e { .Timeout | 3 as x => 1, _ => 2 } }"
        ),
        [
            "can't tell which member of `IoError | ParseError` this pattern is for",
            "this literal can't match a `IoError | u8`",
            "can't tell which member of `u16 | u8` this pattern is for",
            "non-exhaustive patterns: `u8`, `IoError.Bad(_)` and `ParseError.Bad(_)` not covered",
            "non-exhaustive patterns: `ParseError.Eof` and `201..` not covered",
        ]
    );
    // `x` there is the whole union, `IoError | u8`, as both members are allowed.
    assert!(types("enum IoError { Timeout }\nfn g(e: IoError | u8): u32 { match e { .Timeout | 3 as x => 1, _ => 2 } }")
        .contains("x: IoError | u8"));
    assert_eq!(
        warnings(
            "enum IoError { Timeout }\nfn g(e: IoError | u8): u32 { match e { u8 => 1, IoError => 2, .Timeout => 3 } }"
        ),
        ["unreachable pattern"]
    );
}

#[test]
fn which_member_a_value_is_for() {
    assert_eq!(
        errors(
            "enum IoError { Timeout, Bad(u32) }
             enum ParseError { Eof, Bad(u8) }
             fn a(): IoError | ParseError { .Bad(1) }
             fn b(): IoError | ParseError { .Nope }
             fn c(): u8 | u16 { 5 }
             fn d(): (u8, u8) | (u16, u16) { (1, 2) }"
        ),
        [
            "can't tell which member of `IoError | ParseError` `.Bad` is",
            "no member of `IoError | ParseError` has a variant `Nope`",
            "can't tell which member of `u16 | u8` this is",
            "can't tell which member of `(u16, u16) | (u8, u8)` this is",
        ]
    );
}

#[test]
fn variants_without_values_need_no_arm() {
    // `.B` holds a `Never`, which has no values, so no `B` can reach the `match`.
    assert_eq!(
        errors(
            "enum Never {}
             enum E { A(u8), B(Never), C(u8, Never) }
             fn f(e: E): u8 { match e { .A(x) => x } }
             enum List { Cons(&List), Nil }
             fn g(l: List): u8 { match l { .Nil => 0 } }"
        ),
        ["non-exhaustive patterns: `.Cons(_)` not covered"]
    );
}

#[test]
fn types_functions_make_cant_be_matched() {
    // `T` can't be found from what `IoResult` makes of it.
    let src = "struct IoError;\n\
               fn IoResult(T: type): type { core.result.Result.<T, IoError> }\n\
               fn ok(): IoResult(u8) { .Ok(1) }\n\
               fn d<T>(_x: IoResult(T)) {}\n\
               fn main() { d(ok()); d.<u8>(ok()); }";
    let diags = check_types(src).1;
    assert_eq!(diags.len(), 1, "{diags:?}");
    let children: Vec<&str> = diags[0].children.iter().map(|c| c.msg.as_str()).collect();
    assert_eq!(
        children[children.len() - 3..],
        [
            "`d`'s `<..>` parameters can't be found from this type: matching goes through `<..>`, pointers, references, arrays, slices, tuples and `@unsigned_int(N)`, but not other calls or arithmetic",
            "give them, as in `d.<..>(..)`",
            "or make `IoResult` an alias, which can be matched: `const IoResult<T> = ..;`",
        ]
    );
}

#[test]
fn tuples_with_untyped_and_run_time_elements() {
    // `(n, 1)` is converted one element at a time: `n` is only known as the code runs.
    assert_eq!(
        errors("const T2 = (u32, u8);\nfn f(n: u32): u32 { let t: T2 = (n, 1); t.0 }"),
        Vec::<String>::new()
    );
}

#[test]
fn integer_width_impls() {
    // Found for `u8.conv(..)`, with `M` from the argument; `usize` isn't a `uN`; and a
    // concrete impl the generic one covers conflicts with it.
    let src = "trait Conv<T> { fn conv(value: T): Self; }\n\
               impl<const N: u16, const M: u16> Conv<@unsigned_int(M)> for @unsigned_int(N) {\n\
                   fn conv(value: @unsigned_int(M)): Self { value as Self }\n\
               }\n\
               impl Conv<u8> for u4 { fn conv(_v: u8): u4 { 0 } }\n\
               trait Max { const MAX: Self; }\n\
               impl<const N: u16> Max for @unsigned_int(N + 1) { const MAX: Self = 0; }\n\
               fn main() { let _a: u8 = u8.conv(3 as u16); let _b = usize.conv(3 as u8); }";
    assert_eq!(
        errors(src),
        [
            "this impl would never apply",
            "conflicting implementations of trait `Conv.<u8>` for type `u4`",
            "no associated item named `conv` found for `usize`",
        ]
    );
}

#[test]
fn defaults_are_filled_inside_types() {
    // `Box<Expr>` behind `&` or `*`, or in a tuple, is the `Box.<Expr, Global>` it is alone.
    let src = "struct Global;\n\
               struct Box<T, A = Global> { ptr: *mut T, alloc: A }\n\
               struct Expr { n: u32 }\n\
               enum K { E(Box<Expr>), S(Box<Expr>) }\n\
               struct S { b: Box<Expr>, p: (Box.<Expr>, u8), q: *Box<Expr> }\n\
               fn a(k: &K): &Box<Expr> { let e = match k { .E(e) => e, .S(e) => e }; e }\n\
               fn b(s: &S): &Box<Expr> { &s.b }\n\
               fn c(s: &S): &(Box.<Expr>, u8) { &s.p }\n\
               fn d(s: &S): *Box<Expr> { s.q }";
    assert_eq!(errors(src), Vec::<String>::new());
}

#[test]
fn placement_attributes_checked() {
    let src = "#[align(3)] struct A { x: u8 }\n\
               #[link_section] static B: u8 = 1;\n\
               #[no_mangle(x)] static D: u8 = 1;\n\
               #[align(8)] const E: u8 = 1;\n\
               #[no_mangle] fn g<T>(_x: T) {}";
    assert_eq!(
        errors(src),
        [
            "`#[align]` written wrong",
            "`#[link_section]` written wrong",
            "`#[no_mangle]` written wrong",
            "`#[align]` goes on a function, a `static`, a struct or an enum",
            "`#[no_mangle]` goes on a function or a `static`",
        ]
    );
}
