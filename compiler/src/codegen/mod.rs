//! LLVM IR from MIR, as text, which `clang` compiles and links.
//!
//! - Every MIR local is a stack slot (an `alloca`), which LLVM's `mem2reg` pass turns into
//!   registers. A place is an address worked out from its local's slot: a field is a byte
//!   offset from [`layout_of`](TyCtxt::layout_of), so the layout of structs, tuples, and enums
//!   is decided in one place, ours. LLVM only sees them as bytes.
//! - A value is one of three [`Repr`]s: nothing, for a type with no size; a scalar in an LLVM
//!   register (an integer, float, `bool`, `char`, or pointer, a pointer to a slice or `str`
//!   being the pair `{ ptr, iN }`); or memory, handled by its address. An enum is its tag
//!   (the discriminant) at offset 0, then the variant's fields.
//! - A constant held in memory is written into compile-time memory as it would be at run
//!   time, and that memory is emitted as a read-only global: its bytes, with the pointers
//!   stored in it as relocations to the globals for what they point to. A `static` is
//!   emitted the same way from its value: writable (`.data`) if it's `static mut`, along
//!   with the memory its value points to, and read-only (`.rodata`) otherwise. A `const`
//!   has no global of its own: it's a constant wherever it's used.
//! - Ochre functions call each other with Ochre's own convention: scalars by value, memory by
//!   pointer to a copy the callee makes, and a return value in memory through a pointer to
//!   where it goes. Functions with an ABI (`extern "C"`) use the C ABI; for now only scalars
//!   and thin pointers cross it.
//! - `==` on anything but plain scalars calls a function made for the type (see [`eq`]):
//!   aggregates compare field by field, and references by what they point to.
//! - Dropping a value calls its type's drop glue (see [`drop`](mod@drop)): its `drop`, then
//!   its fields'.
//! - A failed assertion (overflow, a bounds check, dividing by zero) traps.
//! - Only functions reachable from the program's own are made, so `core`'s unused ones cost
//!   nothing.

mod drop;
mod eq;
mod func;
#[cfg(test)]
pub(crate) mod tests;
mod vtable;

use std::{
    collections::{BTreeMap, HashMap, HashSet, VecDeque},
    fmt::Write as _,
    io::Write as _,
    path::Path,
    process::{Command, Stdio},
    rc::Rc,
};

use num_bigint::BigInt;
use num_traits::{One, Zero};

use crate::{
    ast::Mutability,
    diagnostics::{Diag, ErrorReported},
    eval::{AllocId, AllocKind, Evaluator, Pointer, Value},
    hir::{DefId, DefKind, FloatTy, Hir},
    span::Span,
    symbol::Symbol,
    tcx::{Layout, TagEncoding, TyCtxt},
    ty::{Instance, Ty, TyKind},
};

/// The LLVM IR of the program: every function reachable from those it defines. With `entry`,
/// also a C `main` that calls the program's `fn main`, for an executable.
pub fn emit(tcx: &TyCtxt<'_>, entry: bool) -> Result<String, ErrorReported> {
    let mut cx = Cx::new(tcx);
    let checked = tcx.checked.borrow().clone();
    for inst in &checked {
        if !tcx.in_core(inst.def) && cx.is_runtime(inst) {
            cx.symbol(inst);
        }
    }
    // A `static` placed in a section or exported is made though nothing uses it, as a
    // boot header or a table the assembly reads.
    for (def, d) in tcx.hir.defs.iter_enumerated() {
        if matches!(d.kind, DefKind::Global(_))
            && (tcx.link_section(def).is_some() || tcx.is_no_mangle(def))
            && tcx.captures(def).is_empty()
        {
            cx.global(def, &Instance::mono(def), d.span);
        }
    }
    let main = if entry { cx.main() } else { None };
    while let Some(inst) = cx.queue.pop_front() {
        cx.define(&inst);
    }
    if let Some(main) = main {
        cx.entry(&main);
    }
    if cx.failed {
        return Err(ErrorReported);
    }

    let mut out = String::from("; Made by Ochre.\n");
    if let Some(triple) = tcx.target.triple {
        let _ = writeln!(out, "target triple = \"{triple}\"");
    }
    let decls = cx.decls.values().cloned().collect::<String>();
    // With no libc, what LLVM calls for copies and fills, unless the program has its own.
    let mut mem_fns = String::new();
    if tcx.target.freestanding {
        for (name, body) in mem_fns_ir(cx.ptr_bits()) {
            let sym = format!("@\"{name}\"(");
            if !cx.fns.contains(&sym) && !decls.contains(&sym) {
                mem_fns.push_str(&body);
            }
        }
    }
    // What's placed in a section is kept, by LLVM and the linker, though nothing refers
    // to it.
    let mut used_list = String::new();
    if !cx.used.is_empty() {
        let ptrs: Vec<String> = cx.used.iter().map(|name| format!("ptr {name}")).collect();
        let _ = writeln!(
            used_list,
            "@llvm.used = appending global [{} x ptr] [{}], section \"llvm.metadata\"",
            ptrs.len(),
            ptrs.join(", ")
        );
    }
    for text in [&cx.globals, &decls, &cx.fns, &mem_fns, &used_list] {
        if !text.is_empty() {
            out.push('\n');
            out.push_str(text);
        }
    }
    Ok(out)
}

/// `memcpy`, `memmove` and `memset`, which LLVM turns copies and fills into calls of, for
/// a freestanding program, where no libc has them. Byte by byte, and `"no-builtins"`, so
/// LLVM doesn't turn their loops back into calls of themselves. Weak, so one linked in from
/// elsewhere is used instead.
fn mem_fns_ir(ptr_bits: u16) -> [(&'static str, String); 3] {
    let n = format!("i{ptr_bits}");
    // A loop over the bytes from `%{p}i = from` until it's `to`, stepping by `step`, entered
    // from the block `from_block`, running `each` (given the byte's index) for each.
    let byte_loop = |p: &str,
                     from_block: &str,
                     from: &str,
                     to: &str,
                     step: i32,
                     each: &dyn Fn(&str) -> String| {
        let at = if step > 0 {
            format!("%{p}i")
        } else {
            format!("%{p}next")
        };
        format!(
            "  br label %{p}loop\n\
             {p}loop:\n  %{p}i = phi {n} [{from}, %{from_block}], [%{p}next, %{p}body]\n  \
             %{p}done = icmp eq {n} %{p}i, {to}\n  br i1 %{p}done, label %{p}end, label %{p}body\n\
             {p}body:\n  %{p}next = add {n} %{p}i, {step}\n{}  br label %{p}loop\n\
             {p}end:\n",
            each(&at)
        )
    };
    let copy = |p: &str| {
        let n = n.clone();
        let p = p.to_string();
        move |at: &str| {
            format!(
                "  %{p}sp = getelementptr i8, ptr %s, {n} {at}\n  %{p}b = load i8, ptr %{p}sp\n  \
                 %{p}dp = getelementptr i8, ptr %d, {n} {at}\n  store i8 %{p}b, ptr %{p}dp\n"
            )
        }
    };
    let define = |name: &str, params: &str, body: String| {
        format!("\ndefine weak ptr @\"{name}\"({params}) \"no-builtins\" {{\nstart:\n{body}}}\n")
    };
    let memcpy = define(
        "memcpy",
        &format!("ptr %d, ptr %s, {n} %len"),
        format!(
            "{}  ret ptr %d\n",
            byte_loop("", "start", "0", "%len", 1, &copy(""))
        ),
    );
    // Forward if the destination is before the source, so each byte is read before it's
    // written over; backward otherwise.
    let memmove = define(
        "memmove",
        &format!("ptr %d, ptr %s, {n} %len"),
        format!(
            "  %di = ptrtoint ptr %d to {n}\n  %si = ptrtoint ptr %s to {n}\n  %fwd = icmp ule {n} %di, %si\n  \
             br i1 %fwd, label %front, label %back\nfront:\n{}  ret ptr %d\nback:\n{}  ret ptr %d\n",
            byte_loop("f", "front", "0", "%len", 1, &copy("f")),
            byte_loop("b", "back", "%len", "0", -1, &copy("b")),
        ),
    );
    let fill = |at: &str| {
        format!("  %dp = getelementptr i8, ptr %d, {n} {at}\n  store i8 %byte, ptr %dp\n")
    };
    let memset = define(
        "memset",
        &format!("ptr %d, i32 %c, {n} %len"),
        format!(
            "  %byte = trunc i32 %c to i8\n{}  ret ptr %d\n",
            byte_loop("", "start", "0", "%len", 1, &fill)
        ),
    );
    [("memcpy", memcpy), ("memmove", memmove), ("memset", memset)]
}

/// How to build: for the target, an executable, or with `object`, an object file to link
/// elsewhere; with `args` passed on to `clang` (and so to the linker), as `-T kernel.ld`.
pub struct LinkOptions<'a> {
    pub target: crate::tcx::Target,
    pub object: bool,
    pub args: &'a [String],
}

/// Compiles `ir` into an executable or object file at `out`, with `clang`. A freestanding
/// target links with `lld` and nothing else: no C runtime, and no libc.
pub fn link(ir: &str, out: &Path, options: &LinkOptions<'_>) -> Result<(), String> {
    let mut cmd = Command::new("clang");
    cmd.args(["-x", "ir", "-", "-Wno-override-module"]);
    if let Some(triple) = options.target.triple {
        cmd.arg(format!("--target={triple}"));
    }
    if options.target.freestanding {
        cmd.arg("-ffreestanding");
        if !options.object {
            cmd.args(["-nostdlib", "-static", "-fuse-ld=lld"]);
        }
    }
    if options.object {
        cmd.arg("-c");
    }
    // What follows (assembly or C files, say) is told apart by its extension again.
    if !options.args.is_empty() {
        cmd.args(["-x", "none"]).args(options.args);
    }
    let mut clang = cmd
        .arg("-o")
        .arg(out)
        .stdin(Stdio::piped())
        .spawn()
        .map_err(|e| format!("couldn't run `clang`: {e}"))?;
    let mut stdin = clang.stdin.take().expect("`clang`'s input is piped");
    stdin
        .write_all(ir.as_bytes())
        .map_err(|e| format!("couldn't give `clang` the LLVM IR: {e}"))?;
    drop(stdin);
    let status = clang
        .wait()
        .map_err(|e| format!("`clang` didn't finish: {e}"))?;
    if status.success() {
        Ok(())
    } else {
        Err(format!("`clang` failed ({status})"))
    }
}

/// How a value of a type is held.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum Repr {
    /// A type with no size: `()`, `!`, a function's own type. There's nothing to hold.
    Zst,
    Scalar(Scalar),
    /// Everything else: structs, tuples, enums, and arrays, held in memory and handled by
    /// their address.
    Mem,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum Scalar {
    /// `i1` in a register and `i8` in memory, as only `0` and `1` are stored.
    Bool,
    /// An integer, or a `char` (an unsigned 32-bit one).
    Int {
        bits: u16,
        signed: bool,
    },
    Float(FloatTy),
    /// A reference or pointer to something sized, or a function pointer.
    Ptr,
    /// A reference or pointer to a slice or `str`, with its length.
    FatPtr,
    /// A reference or pointer to a `dyn Trait`, with the vtable for the value's type.
    DynPtr,
}

impl Scalar {
    /// Its LLVM type in a register.
    fn llvm(self, ptr_bits: u16) -> String {
        match self {
            Scalar::Bool => "i1".to_string(),
            Scalar::Int { bits, .. } => format!("i{bits}"),
            Scalar::Float(float) => float_ty(float).to_string(),
            Scalar::Ptr => "ptr".to_string(),
            Scalar::FatPtr => format!("{{ ptr, i{ptr_bits} }}"),
            Scalar::DynPtr => "{ ptr, ptr }".to_string(),
        }
    }

    /// Whether it's a pointer with metadata: a [`FatPtr`](Scalar::FatPtr) or a
    /// [`DynPtr`](Scalar::DynPtr).
    fn is_wide(self) -> bool {
        matches!(self, Scalar::FatPtr | Scalar::DynPtr)
    }

    /// The LLVM type of a wide pointer's metadata.
    fn meta_llvm(self, ptr_bits: u16) -> String {
        match self {
            Scalar::DynPtr => "ptr".to_string(),
            _ => format!("i{ptr_bits}"),
        }
    }

    /// Its LLVM type in memory.
    fn mem(self, ptr_bits: u16) -> String {
        match self {
            Scalar::Bool => "i8".to_string(),
            _ => self.llvm(ptr_bits),
        }
    }
}

fn float_ty(float: FloatTy) -> &'static str {
    match float {
        FloatTy::F16 => "half",
        FloatTy::F32 => "float",
        FloatTy::F64 => "double",
        FloatTy::F128 => "fp128",
    }
}

/// How a function takes one argument, or gives back its result.
#[derive(Clone, Debug)]
enum Pass {
    /// A type with no size: not passed at all.
    Ignore,
    /// In a register, of the LLVM type, with the attribute (`signext` or `zeroext`, which
    /// the C ABI wants for integers narrower than an `int`).
    Direct { ty: String, attr: &'static str },
    /// By pointer: to a copy for an argument, to where it goes for the result.
    Indirect,
}

impl Pass {
    /// The LLVM type and attribute, as in a parameter list: `i8 signext`.
    fn param(&self) -> Option<String> {
        match self {
            Pass::Ignore => None,
            Pass::Direct { ty, attr: "" } => Some(ty.clone()),
            Pass::Direct { ty, attr } => Some(format!("{ty} {attr}")),
            Pass::Indirect => Some("ptr".to_string()),
        }
    }
}

struct FnAbi {
    ret: Pass,
    params: Vec<Pass>,
}

impl FnAbi {
    /// The return type as written before the name: `void`, or `signext i8`.
    fn ret(&self) -> String {
        match &self.ret {
            Pass::Direct { ty, attr: "" } => ty.clone(),
            Pass::Direct { ty, attr } => format!("{attr} {ty}"),
            Pass::Ignore | Pass::Indirect => "void".to_string(),
        }
    }
}

/// What writes instructions: a function's body, or a helper's.
trait Emit {
    /// Writes an instruction.
    fn ins(&mut self, text: String);
    /// Writes an instruction that gives a value, and returns its name.
    fn val(&mut self, text: String) -> String;
}

/// What's needed to read or write which variant a value of an enum holds.
struct TagInfo {
    encoding: TagEncoding,
    /// The bits of the representation type, which discriminants are, and the tag's
    /// alignment if there's a tag.
    repr_bits: u16,
    tag_align: u64,
    discrs: Vec<BigInt>,
    usize: String,
}

impl TagInfo {
    /// The discriminant of the enum at `addr`, an `i{repr_bits}`.
    fn read(&self, e: &mut impl Emit, addr: &str) -> String {
        let bits = self.repr_bits;
        let (dataful, niche, first) = match &self.encoding {
            TagEncoding::Direct => {
                return e.val(format!(
                    "load i{bits}, ptr {addr}, align {}",
                    self.tag_align
                ));
            }
            TagEncoding::Niche {
                dataful,
                niche,
                first,
            } => (*dataful as usize, niche, *first),
        };
        let nbits = niche.size as u16 * 8;
        let at = if niche.offset == 0 {
            addr.to_string()
        } else {
            e.val(format!(
                "getelementptr inbounds i8, ptr {addr}, {} {}",
                self.usize, niche.offset
            ))
        };
        let raw = e.val(format!("load i{nbits}, ptr {at}, align {}", niche.size));
        let lit = |n: u128, bits: u16| int_lit(&BigInt::from(n), bits);
        let others = self.discrs.len() as u128 - 1;
        let dataful_discr = int_lit(&self.discrs[dataful], bits);
        // The usual case, discriminants numbering the variants: the variant is the value's
        // rank among the others, skipping `dataful`.
        if self
            .discrs
            .iter()
            .enumerate()
            .all(|(i, d)| *d == BigInt::from(i))
        {
            let rank = e.val(format!("sub i{nbits} {raw}, {}", lit(first, nbits)));
            let is_other = e.val(format!("icmp ult i{nbits} {rank}, {}", lit(others, nbits)));
            let rank = match nbits.cmp(&bits) {
                std::cmp::Ordering::Equal => rank,
                std::cmp::Ordering::Greater => e.val(format!("trunc i{nbits} {rank} to i{bits}")),
                std::cmp::Ordering::Less => e.val(format!("zext i{nbits} {rank} to i{bits}")),
            };
            let past = e.val(format!(
                "icmp uge i{bits} {rank}, {}",
                lit(dataful as u128, bits)
            ));
            let skip = e.val(format!("zext i1 {past} to i{bits}"));
            let index = e.val(format!("add i{bits} {rank}, {skip}"));
            return e.val(format!(
                "select i1 {is_other}, i{bits} {index}, i{bits} {dataful_discr}"
            ));
        }
        let mut discr = dataful_discr;
        let mut rank = 0;
        for (i, d) in self.discrs.iter().enumerate() {
            if i == dataful {
                continue;
            }
            let value = lit(first.wrapping_add(rank) & niche.mask(), nbits);
            let is = e.val(format!("icmp eq i{nbits} {raw}, {value}"));
            discr = e.val(format!(
                "select i1 {is}, i{bits} {}, i{bits} {discr}",
                int_lit(d, bits)
            ));
            rank += 1;
        }
        discr
    }

    /// Records that the enum at `addr` holds `variant`, whose fields are written already.
    fn write(&self, e: &mut impl Emit, addr: &str, variant: u32) {
        match &self.encoding {
            TagEncoding::Direct => {
                let bits = self.repr_bits;
                let discr = int_lit(&self.discrs[variant as usize], bits);
                e.ins(format!(
                    "store i{bits} {discr}, ptr {addr}, align {}",
                    self.tag_align
                ));
            }
            TagEncoding::Niche { dataful, .. } if *dataful == variant => {}
            TagEncoding::Niche {
                dataful,
                niche,
                first,
            } => {
                let rank = u128::from(variant - u32::from(variant > *dataful));
                let value = first.wrapping_add(rank) & niche.mask();
                let nbits = niche.size as u16 * 8;
                let at = if niche.offset == 0 {
                    addr.to_string()
                } else {
                    e.val(format!(
                        "getelementptr inbounds i8, ptr {addr}, {} {}",
                        self.usize, niche.offset
                    ))
                };
                let value = int_lit(&BigInt::from(value), nbits);
                e.ins(format!(
                    "store i{nbits} {value}, ptr {at}, align {}",
                    niche.size
                ));
            }
        }
    }
}

/// The text of a helper function being written: a type's `==` or drop glue.
#[derive(Default)]
struct Writer {
    out: String,
    next: u32,
}

impl Emit for Writer {
    fn ins(&mut self, text: String) {
        let _ = writeln!(self.out, "  {text}");
    }

    fn val(&mut self, text: String) -> String {
        self.next += 1;
        let name = format!("%t{}", self.next);
        self.ins(format!("{name} = {text}"));
        name
    }
}

impl Writer {
    fn label(&mut self, name: &str) {
        let _ = writeln!(self.out, "{name}:");
    }

    /// `addr` plus `offset` bytes.
    fn offset(&mut self, addr: &str, offset: u64, usize: &str) -> String {
        if offset == 0 {
            return addr.to_string();
        }
        self.val(format!(
            "getelementptr inbounds i8, ptr {addr}, {usize} {offset}"
        ))
    }
}

/// The module being made.
struct Cx<'a, 'tcx> {
    tcx: &'a TyCtxt<'tcx>,
    /// Function instances named but not yet defined.
    queue: VecDeque<Instance>,
    /// Each function instance's symbol.
    names: HashMap<Instance, String>,
    taken: HashSet<String>,
    /// `declare`s, of `extern` functions and LLVM intrinsics, by name.
    decls: BTreeMap<String, String>,
    /// The global holding each string literal's bytes.
    strs: HashMap<Symbol, String>,
    /// The global holding each allocation from compile-time memory that's pointed to.
    allocs: HashMap<AllocId, String>,
    /// The global holding each constant without pointers, by its initializer and alignment.
    consts: HashMap<(String, u64), String>,
    /// The function comparing two values of each type with `==` (see [`eq`]), and two runs
    /// of values of each type.
    eq_fns: HashMap<Ty, String>,
    elems_eq_fns: HashMap<Ty, String>,
    /// The drop glue of each type (see [`drop`](mod@drop)).
    drop_fns: HashMap<Ty, String>,
    /// Each type's vtable for each trait (see [`vtable`](mod@vtable)).
    vtables: HashMap<(Ty, Instance), String>,
    /// Each type's type descriptor (see [`rtti`](crate::tcx::DESCRIPTOR_HEADER)).
    descriptors: HashMap<Ty, String>,
    /// What `@llvm.used` keeps: what `#[link_section]` puts in a section.
    used: Vec<String>,
    globals: String,
    fns: String,
    failed: bool,
}

impl<'a, 'tcx> Cx<'a, 'tcx> {
    fn new(tcx: &'a TyCtxt<'tcx>) -> Cx<'a, 'tcx> {
        Cx {
            tcx,
            queue: VecDeque::new(),
            names: HashMap::new(),
            taken: HashSet::new(),
            decls: BTreeMap::new(),
            strs: HashMap::new(),
            allocs: HashMap::new(),
            consts: HashMap::new(),
            eq_fns: HashMap::new(),
            elems_eq_fns: HashMap::new(),
            drop_fns: HashMap::new(),
            vtables: HashMap::new(),
            descriptors: HashMap::new(),
            used: vec![],
            globals: String::new(),
            fns: String::new(),
            failed: false,
        }
    }

    fn span(&self, def: DefId) -> Span {
        self.tcx.hir.def(def).span
    }

    fn error(&mut self, span: Span, msg: impl Into<String>) {
        self.tcx.dcx.emit(Diag::error(msg).primary(span, ""));
        self.failed = true;
    }

    /// Reports something this backend can't compile yet.
    fn unsupported(&mut self, span: Span, what: &str) {
        self.error(span, format!("the LLVM backend can't compile {what} yet"));
    }

    /// Whether `inst` is a function with a body that runs at run time.
    fn is_runtime(&self, inst: &Instance) -> bool {
        matches!(&self.tcx.hir.def(inst.def).kind, DefKind::Fn(f) if f.body.is_some())
            && self
                .tcx
                .typeck(inst, self.span(inst.def))
                .is_ok_and(|r| !r.comptime_only)
    }

    /// Whether `def` is a function with an ABI, as `extern` functions have, which callers
    /// outside Ochre may use.
    fn is_c_abi(&self, def: DefId) -> bool {
        matches!(&self.tcx.hir.def(def).kind, DefKind::Fn(f) if f.abi.is_some())
    }

    /// The symbol of a function instance, which is then defined if it has a body. A function
    /// with an ABI keeps its own name, for the code it's shared with; the rest are named for
    /// their instance, as in `@"ochre:Vec(u8).push"`, and are private to the module.
    fn symbol(&mut self, inst: &Instance) -> String {
        if let Some(name) = self.names.get(inst) {
            return name.clone();
        }
        let def = self.tcx.hir.def(inst.def);
        let DefKind::Fn(f) = &def.kind else {
            unreachable!("only functions are called");
        };
        let name = if let Some(abi) = f.abi {
            if let Some(abi_name) = abi.name
                && abi_name.as_str() != "C"
            {
                self.unsupported(abi.span, &format!("`extern \"{abi_name}\"` functions"));
            }
            let symbol = def.name.expect("a function with an ABI has a name").symbol;
            // Defined here, it's the one function with that name. Two `extern` blocks may
            // declare the same one.
            if f.body.is_some() {
                self.exported_name(symbol, def.span)
            } else {
                quote(symbol.as_str())
            }
        } else if self.tcx.is_no_mangle(inst.def)
            && let Some(name) = def.name
        {
            self.exported_name(name.symbol, def.span)
        } else {
            self.unique_name(&format!("ochre:{}", self.tcx.instance_name(inst)))
        };
        self.taken.insert(name.clone());
        self.names.insert(inst.clone(), name.clone());
        if f.body.is_some() {
            self.queue.push_back(inst.clone());
        }
        name
    }

    /// The symbol of the function `inst`, as an LLVM constant, for calling it or taking its
    /// address. One defined outside the program, an `extern` function, is declared with its
    /// signature, and how it's called is returned too.
    fn fn_ref(&mut self, inst: &Instance, span: Span) -> (String, Option<FnAbi>) {
        let name = self.symbol(inst);
        let has_body =
            matches!(&self.tcx.hir.def(inst.def).kind, DefKind::Fn(f) if f.body.is_some());
        if has_body {
            return (name, None);
        }
        let sig = match self.tcx.fn_ptr_ty(inst) {
            Ok(Some(ty)) => match self.tcx.kind(ty) {
                TyKind::FnPtr(sig) => sig,
                _ => unreachable!("`fn_ptr_ty` is a function pointer type"),
            },
            // An `extern` function has no parameters given while compiling.
            Ok(None) => unreachable!("an `extern` function is never generic"),
            Err(ErrorReported) => {
                self.failed = true;
                return (name, None);
            }
        };
        let abi = self.fn_abi(&sig.params, sig.ret, self.is_c_abi(inst.def), span);
        let params: Vec<String> = abi.params.iter().filter_map(Pass::param).collect();
        let noreturn = if sig.ret == self.tcx.types.never {
            " noreturn"
        } else {
            ""
        };
        let decl = format!(
            "declare {} {name}({}){noreturn}\n",
            abi.ret(),
            params.join(", ")
        );
        self.declare(&name, || decl);
        (name, Some(abi))
    }

    fn define(&mut self, inst: &Instance) {
        let span = self.span(inst.def);
        if !self.is_runtime(inst) {
            let name = self.tcx.instance_name(inst);
            self.error(
                span,
                format!("`{name}` only runs while compiling, so it can't be called at run time"),
            );
            return;
        }
        match self.tcx.mir(inst, span) {
            Ok(body) => func::define(self, &body),
            // Already reported.
            Err(ErrorReported) => self.failed = true,
        }
    }

    /// The program's `fn main`, at the top of its root file.
    fn main(&mut self) -> Option<Instance> {
        let DefKind::Mod { items } = &self.tcx.hir.def(Hir::ROOT).kind else {
            unreachable!("the root is a module");
        };
        let main = items.iter().copied().find(|&item| {
            let def = self.tcx.hir.def(item);
            matches!(def.kind, DefKind::Fn(_))
                && def.name.is_some_and(|n| n.symbol.as_str() == "main")
        });
        let Some(main) = main else {
            self.error(
                self.span(Hir::ROOT),
                "there's no `fn main` for the program to start at",
            );
            return None;
        };
        let inst = Instance::mono(main);
        if !self.is_runtime(&inst) {
            self.error(
                self.span(main),
                "`main` has to be a function that runs at run time",
            );
            return None;
        }
        self.symbol(&inst);
        Some(inst)
    }

    /// The C `main`, which calls the program's and exits with its result: `0` for `()`.
    fn entry(&mut self, main: &Instance) {
        let span = self.span(main.def);
        let Ok(body) = self.tcx.mir(main, span) else {
            self.failed = true;
            return;
        };
        let ret = body.locals[crate::mir::RETURN_PLACE].ty;
        if body.arg_count > 0 {
            self.error(span, "`main` can't take arguments");
            return;
        }
        let name = self.symbol(main);
        let mut text = String::from("define i32 @main() {\nstart:\n");
        match self.repr(ret, span) {
            Repr::Zst => {
                let _ = writeln!(text, "  call void {name}()");
                if ret == self.tcx.types.never {
                    text.push_str("  unreachable\n");
                } else {
                    text.push_str("  ret i32 0\n");
                }
            }
            Repr::Scalar(Scalar::Int { bits, signed }) => {
                let _ = writeln!(text, "  %r = call i{bits} {name}()");
                let code = match bits.cmp(&32) {
                    std::cmp::Ordering::Equal => "%r".to_string(),
                    std::cmp::Ordering::Less => {
                        let ext = if signed { "sext" } else { "zext" };
                        let _ = writeln!(text, "  %c = {ext} i{bits} %r to i32");
                        "%c".to_string()
                    }
                    std::cmp::Ordering::Greater => {
                        let _ = writeln!(text, "  %c = trunc i{bits} %r to i32");
                        "%c".to_string()
                    }
                };
                let _ = writeln!(text, "  ret i32 {code}");
            }
            _ => {
                let ty = self.tcx.ty_to_string(ret);
                self.error(
                    span,
                    format!("`main` returns `{ty}`, but it has to return `()` or an integer"),
                );
                return;
            }
        }
        text.push_str("}\n");
        self.fns.push('\n');
        self.fns.push_str(&text);
    }

    // -----------------------------------------------------------------------------------------
    // Types
    // -----------------------------------------------------------------------------------------

    fn ptr_bits(&self) -> u16 {
        self.tcx.target.ptr_bits
    }

    /// The layout of `ty`. One that can't be worked out has been reported, and gives that of
    /// `()`, so that the rest of the function can be looked at.
    fn layout(&mut self, ty: Ty, span: Span) -> Rc<Layout> {
        match self.tcx.layout_of(ty, span) {
            Ok(layout) => layout,
            Err(ErrorReported) => {
                self.failed = true;
                self.tcx
                    .layout_of(self.tcx.types.unit, span)
                    .expect("`()` has a layout")
            }
        }
    }

    fn repr(&mut self, ty: Ty, span: Span) -> Repr {
        let tcx = self.tcx;
        let is_unsized = |ty| matches!(tcx.kind(ty), TyKind::Str | TyKind::Slice(_));
        match tcx.kind(ty) {
            TyKind::Ref(_, pointee) | TyKind::Ptr(_, pointee)
                if matches!(tcx.kind(pointee), TyKind::Dyn(_)) =>
            {
                Repr::Scalar(Scalar::DynPtr)
            }
            TyKind::Pattern(base, _) => self.repr(base, span),
            TyKind::Bool => Repr::Scalar(Scalar::Bool),
            TyKind::Char => Repr::Scalar(Scalar::Int {
                bits: 32,
                signed: false,
            }),
            TyKind::Int(int) => match tcx.int_bits(int) {
                0 => Repr::Zst,
                bits => Repr::Scalar(Scalar::Int {
                    bits,
                    signed: int.signed,
                }),
            },
            TyKind::Float(float) => Repr::Scalar(Scalar::Float(float)),
            TyKind::Ref(_, pointee) | TyKind::Ptr(_, pointee) if is_unsized(pointee) => {
                Repr::Scalar(Scalar::FatPtr)
            }
            TyKind::Ref(..) | TyKind::Ptr(..) | TyKind::FnPtr(_) => Repr::Scalar(Scalar::Ptr),
            TyKind::Never | TyKind::FnDef(_) => Repr::Zst,
            _ if self.layout(ty, span).size == 0 => Repr::Zst,
            _ => Repr::Mem,
        }
    }

    /// How a function with these parameter and return types passes them: by Ochre's
    /// convention, or with `c_abi`, by C's, reporting what can't cross it yet.
    fn fn_abi(&mut self, params: &[Ty], ret: Ty, c_abi: bool, span: Span) -> FnAbi {
        FnAbi {
            ret: self.pass(ret, c_abi, span),
            params: params
                .iter()
                .map(|&ty| self.pass(ty, c_abi, span))
                .collect(),
        }
    }

    fn pass(&mut self, ty: Ty, c_abi: bool, span: Span) -> Pass {
        let ptr_bits = self.ptr_bits();
        match self.repr(ty, span) {
            Repr::Zst => Pass::Ignore,
            Repr::Mem if !c_abi => Pass::Indirect,
            Repr::Scalar(scalar) if !c_abi => Pass::Direct {
                ty: scalar.llvm(ptr_bits),
                attr: "",
            },
            Repr::Scalar(scalar @ (Scalar::Float(_) | Scalar::Ptr)) => Pass::Direct {
                ty: scalar.llvm(ptr_bits),
                attr: "",
            },
            Repr::Scalar(Scalar::Bool) => Pass::Direct {
                ty: "i1".to_string(),
                attr: "zeroext",
            },
            Repr::Scalar(Scalar::Int { bits, signed })
                if matches!(bits, 8 | 16 | 32 | 64 | 128) =>
            {
                Pass::Direct {
                    ty: format!("i{bits}"),
                    attr: {
                        let target = self.tcx.target;
                        match (bits, signed) {
                            (32, _) if target.sign_extends_int32 => "signext",
                            (8 | 16, true) if target.extends_small_ints => "signext",
                            (8 | 16, false) if target.extends_small_ints => "zeroext",
                            _ => "",
                        }
                    },
                }
            }
            Repr::Scalar(Scalar::Int { .. }) => {
                let ty = self.tcx.ty_to_string(ty);
                self.error(
                    span,
                    format!("C has no type like `{ty}`, so it can't be passed to or from C"),
                );
                Pass::Ignore
            }
            Repr::Scalar(Scalar::FatPtr | Scalar::DynPtr) | Repr::Mem => {
                let ty = self.tcx.ty_to_string(ty);
                self.unsupported(span, &format!("passing a `{ty}` to or from C"));
                Pass::Ignore
            }
        }
    }

    // -----------------------------------------------------------------------------------------
    // Constants
    // -----------------------------------------------------------------------------------------

    /// The global holding the bytes of a string literal.
    fn str_global(&mut self, s: Symbol) -> String {
        if let Some(name) = self.strs.get(&s) {
            return name.clone();
        }
        let name = format!("@str.{}", self.strs.len());
        let bytes = s.as_str().as_bytes();
        let init = if bytes.is_empty() {
            "zeroinitializer".to_string()
        } else {
            format!("c\"{}\"", escape(bytes))
        };
        let _ = writeln!(
            self.globals,
            "{name} = private unnamed_addr constant [{} x i8] {init}, align 1",
            bytes.len()
        );
        self.strs.insert(s, name.clone());
        name
    }

    /// A pointer worked out while compiling, as an LLVM constant: to a function, into
    /// read-only memory, or made from an integer.
    fn pointer(&mut self, ptr: Pointer, span: Span) -> Option<String> {
        let usize = format!("i{}", self.ptr_bits());
        let Some(alloc) = ptr.alloc else {
            return Some(format!("inttoptr ({usize} {} to ptr)", ptr.offset));
        };
        // A pointer to a function.
        let func = self.tcx.memory.borrow().fn_at(ptr).cloned();
        if let Some(inst) = func {
            return Some(self.fn_ref(&inst, span).0);
        }
        // A pointer to a vtable, stored beside one to a `dyn` value.
        let vtable = self.tcx.memory.borrow().vtable_at(alloc).cloned();
        if let Some((ty, tr)) = vtable {
            return Some(self.vtable(ty, &tr, span));
        }
        let global = self.alloc_global(alloc, span)?;
        Some(match ptr.offset {
            0 => global,
            offset => format!("getelementptr inbounds (i8, ptr {global}, {usize} {offset})"),
        })
    }

    /// A pointer to the global `def`, whose value was worked out while compiling: in
    /// `.data` if it's `let mut`, else in `.rodata`. `inst` is the function using it, for
    /// errors.
    fn global(&mut self, def: DefId, inst: &Instance, span: Span) -> Option<String> {
        let mut ev = Evaluator::new(self.tcx, inst);
        let Ok(alloc) = ev.global_alloc(def, span) else {
            self.failed = true;
            return None;
        };
        self.alloc_global(alloc, span)
    }

    /// Whether `def` is a `static mut`.
    fn is_mut_global(&self, def: DefId) -> bool {
        matches!(&self.tcx.hir.def(def).kind, DefKind::Global(g) if g.mutability == Mutability::Mut)
    }

    /// The LLVM global holding `alloc`, an allocation of compile-time memory, made the first
    /// time it's needed. Its bytes are emitted as they are (uninitialized ones as zero), but
    /// for the pointers stored in it, which become relocations to what they point to.
    ///
    /// A global's own allocation is named after it. It, and the memory its value points
    /// to, can be written at run time if the global is `static mut`. Other memory is read-only.
    fn alloc_global(&mut self, alloc: AllocId, span: Span) -> Option<String> {
        if let Some(global) = self.allocs.get(&alloc) {
            return Some(global.clone());
        }
        let (bytes, relocs, align, mutable, kind) = {
            let memory = self.tcx.memory.borrow();
            let a = memory.get(alloc);
            (
                a.emitted_bytes(),
                a.relocs().collect::<Vec<_>>(),
                a.align,
                a.mutable,
                a.kind,
            )
        };
        if mutable {
            self.unsupported(span, "pointers to mutable memory made while compiling");
            return None;
        }
        let writable = match kind {
            AllocKind::Global(def) | AllocKind::Interned(def) => self.is_mut_global(def),
            _ => false,
        };
        let (global, decl) = match kind {
            AllocKind::Global(def) => {
                let tcx = self.tcx;
                let exported = tcx.is_no_mangle(def);
                let name = match tcx.hir.def(def).name {
                    Some(n) if exported => self.exported_name(n.symbol, tcx.hir.def(def).span),
                    _ => self.unique_name(&format!(
                        "ochre:{}",
                        tcx.instance_name(&Instance::mono(def))
                    )),
                };
                self.allocs.insert(alloc, name.clone());
                if tcx.link_section(def).is_some() {
                    self.used.push(name.clone());
                }
                let decl = match (exported, writable) {
                    (true, true) => "global",
                    (true, false) => "constant",
                    (false, true) => "internal global",
                    (false, false) => "internal constant",
                };
                (name, decl)
            }
            _ if writable => (self.new_alloc_global(alloc), "private global"),
            _ => {
                // Without pointers, the same read-only bytes need only one global.
                if relocs.is_empty() {
                    let init = byte_array(&bytes);
                    let key = (init, align);
                    if let Some(global) = self.consts.get(&key).cloned() {
                        self.allocs.insert(alloc, global.clone());
                        return Some(global);
                    }
                    let global = self.new_alloc_global(alloc);
                    let _ = writeln!(
                        self.globals,
                        "{global} = private unnamed_addr constant {}, align {align}",
                        key.0
                    );
                    self.consts.insert(key, global.clone());
                    return Some(global);
                }
                (
                    self.new_alloc_global(alloc),
                    "private unnamed_addr constant",
                )
            }
        };
        // Named before what it points to is, which may point back.
        let ptr_size = usize::from(self.ptr_bits() / 8);
        let (mut tys, mut vals) = (vec![], vec![]);
        let mut at = 0;
        let bytes_between = |tys: &mut Vec<String>, vals: &mut Vec<String>, part: &[u8]| {
            if !part.is_empty() {
                tys.push(format!("[{} x i8]", part.len()));
                vals.push(byte_array(part));
            }
        };
        for (offset, target) in relocs {
            let offset = offset as usize;
            bytes_between(&mut tys, &mut vals, &bytes[at..offset]);
            let mut word = [0; 8];
            word[..ptr_size].copy_from_slice(&bytes[offset..offset + ptr_size]);
            let target = self.pointer(Pointer::new(target, u64::from_le_bytes(word)), span)?;
            tys.push("ptr".to_string());
            vals.push(format!("ptr {target}"));
            at = offset + ptr_size;
        }
        bytes_between(&mut tys, &mut vals, &bytes[at..]);
        let section = match kind {
            AllocKind::Global(def) => self
                .tcx
                .link_section(def)
                .map(|s| format!(", section \"{}\"", escape(s.as_str().as_bytes()))),
            _ => None,
        };
        let _ = writeln!(
            self.globals,
            "{global} = {decl} <{{ {} }}> <{{ {} }}>{}, align {align}",
            tys.join(", "),
            vals.join(", "),
            section.unwrap_or_default()
        );
        Some(global)
    }

    /// The symbol a `#[no_mangle]` definition is exported as: its own name, which nothing
    /// else may have.
    fn exported_name(&mut self, name: Symbol, span: Span) -> String {
        let quoted = quote(name.as_str());
        if self.taken.contains(&quoted) {
            self.error(span, format!("two definitions are exported as `{name}`"));
        }
        self.taken.insert(quoted.clone());
        quoted
    }

    /// `base` as a quoted LLVM name no function or global has yet, `#2`, `#3`, .. added if
    /// needed, taken now.
    fn unique_name(&mut self, base: &str) -> String {
        let mut name = quote(base);
        let mut n = 1;
        while self.taken.contains(&name) {
            n += 1;
            name = quote(&format!("{base}#{n}"));
        }
        self.taken.insert(name.clone());
        name
    }

    /// How the enum `ty` says which variant it holds, or `None` if its fields have an error
    /// (reported).
    fn tag_info(&mut self, ty: Ty, span: Span) -> Option<TagInfo> {
        let tcx = self.tcx;
        let Ok(adt) = tcx.adt_fields(ty, span) else {
            self.failed = true;
            return None;
        };
        let info = adt.enum_info().expect("only enums have tags");
        let tag_ty = tcx.int(info.repr);
        Some(TagInfo {
            encoding: self.layout(ty, span).tag.clone(),
            repr_bits: tcx.int_bits(info.repr),
            tag_align: self.layout(tag_ty, span).align,
            discrs: info.variants.iter().map(|v| v.discr.clone()).collect(),
            usize: format!("i{}", self.ptr_bits()),
        })
    }

    /// A new name for `alloc`'s global.
    fn new_alloc_global(&mut self, alloc: AllocId) -> String {
        let global = format!("@alloc.{}", self.allocs.len());
        self.allocs.insert(alloc, global.clone());
        global
    }

    /// A constant of a type held in memory, like a struct or enum, as a read-only global
    /// holding its bytes. `inst` is the function using it, for errors.
    fn const_global(
        &mut self,
        value: &Value,
        ty: Ty,
        inst: &Instance,
        span: Span,
    ) -> Option<String> {
        let layout = self.layout(ty, span);
        let alloc =
            self.tcx
                .memory
                .borrow_mut()
                .allocate(layout.size, layout.align, true, AllocKind::Temp);
        let mut ev = Evaluator::new(self.tcx, inst);
        if ev
            .write_value(Pointer::new(alloc, 0), ty, value, span)
            .is_err()
        {
            self.failed = true;
            return None;
        }
        self.tcx.memory.borrow_mut().get_mut(alloc).mutable = false;
        self.alloc_global(alloc, span)
    }

    /// Declares an LLVM intrinsic, or anything else outside the module, once.
    fn declare(&mut self, name: &str, decl: impl FnOnce() -> String) {
        if !self.decls.contains_key(name) {
            let decl = decl();
            self.decls.insert(name.to_string(), decl);
        }
    }
}

/// `n` as an LLVM constant of type `iN`: wrapped into the range of a signed `bits`-bit
/// integer, which is how LLVM reads it. `i1` constants are `true` and `false`.
fn int_lit(n: &BigInt, bits: u16) -> String {
    if bits == 1 {
        return if (n % 2u8).is_zero() { "false" } else { "true" }.to_string();
    }
    let modulus = BigInt::one() << bits;
    let mut v = n % &modulus;
    if v < BigInt::zero() {
        v += &modulus;
    }
    if v >= &modulus >> 1u8 {
        v -= &modulus;
    }
    v.to_string()
}

/// A float constant, from its IEEE bits, in LLVM's hexadecimal forms. A `float` is written as
/// the `double` with the same value.
fn float_lit(float: FloatTy, bits: u128) -> String {
    match float {
        FloatTy::F16 => format!("0xH{:04X}", bits as u16),
        FloatTy::F32 => format!(
            "0x{:016X}",
            f64::from(f32::from_bits(bits as u32)).to_bits()
        ),
        FloatTy::F64 => format!("0x{:016X}", bits as u64),
        // The low 64 bits, then the high ones.
        FloatTy::F128 => format!("0xL{:016X}{:016X}", bits as u64, (bits >> 64) as u64),
    }
}

/// Bytes as a typed LLVM constant: `[3 x i8] c"abc"`.
fn byte_array(bytes: &[u8]) -> String {
    if bytes.iter().all(|&b| b == 0) {
        format!("[{} x i8] zeroinitializer", bytes.len())
    } else {
        format!("[{} x i8] c\"{}\"", bytes.len(), escape(bytes))
    }
}

/// Bytes as the inside of an LLVM `c"..."` string.
fn escape(bytes: &[u8]) -> String {
    let mut out = String::new();
    for &b in bytes {
        if b.is_ascii_graphic() && b != b'"' && b != b'\\' || b == b' ' {
            out.push(char::from(b));
        } else {
            let _ = write!(out, "\\{b:02X}");
        }
    }
    out
}

/// A global's name, quoted: `@"ochre:foo"`.
fn quote(name: &str) -> String {
    format!("@\"{}\"", escape(name.as_bytes()))
}
