//! `==` on values that aren't plain scalars: one function per type, comparing two values
//! of it in memory, as the evaluator does while compiling. Fields are compared one by one,
//! floats as IEEE says, an enum by its tag and then that variant's fields, arrays and
//! slices element by element, and a reference by what it points to. Raw pointers compare
//! their addresses (and lengths).

use std::fmt::Write as _;

use crate::{
    codegen::{Cx, Emit, Repr, Scalar, Writer},
    hir::IntTy,
    span::Span,
    tcx::AdtFields,
    ty::{Ty, TyKind},
};

impl Cx<'_, '_> {
    /// The function `i1 (ptr %a, ptr %b)` saying whether the values of type `ty` at `%a`
    /// and `%b` are equal, made the first time it's needed.
    pub(super) fn eq_fn(&mut self, ty: Ty, span: Span) -> String {
        if let Some(name) = self.eq_fns.get(&ty) {
            return name.clone();
        }
        let name = self.unique_name(&format!("ochre:eq:{}", self.tcx.ty_to_string(ty)));
        // Named first, for types that hold references to themselves.
        self.eq_fns.insert(ty, name.clone());
        let mut w = Writer::default();
        self.eq_body(&mut w, ty, span);
        let _ = writeln!(
            self.fns,
            "\n; `==` on `{}`\ndefine internal i1 {name}(ptr %a, ptr %b) {{\nstart:\n{}}}",
            self.tcx.ty_to_string(ty),
            w.out
        );
        name
    }

    /// The function `i1 (ptr %a, ptr %b, iN %n)` saying whether the `%n` values of type
    /// `elem` from `%a` on equal those from `%b`.
    fn elems_eq_fn(&mut self, elem: Ty, span: Span) -> String {
        if let Some(name) = self.elems_eq_fns.get(&elem) {
            return name.clone();
        }
        let name = self.unique_name(&format!("ochre:eq:[]{}", self.tcx.ty_to_string(elem)));
        self.elems_eq_fns.insert(elem, name.clone());
        let usize = format!("i{}", self.ptr_bits());
        let size = self.layout(elem, span).size;
        let mut w = Writer::default();
        if size == 0 {
            w.ins("ret i1 true".to_string());
        } else {
            let eq = self.eq_fn(elem, span);
            let empty = w.val(format!("icmp eq {usize} %n, 0"));
            w.ins(format!("br i1 {empty}, label %yes, label %loop"));
            w.label("loop");
            w.ins(format!("%i = phi {usize} [ 0, %start ], [ %next, %more ]"));
            let offset = w.val(format!("mul nuw {usize} %i, {size}"));
            let a = w.val(format!(
                "getelementptr inbounds i8, ptr %a, {usize} {offset}"
            ));
            let b = w.val(format!(
                "getelementptr inbounds i8, ptr %b, {usize} {offset}"
            ));
            let same = w.val(format!("call i1 {eq}(ptr {a}, ptr {b})"));
            w.ins(format!("br i1 {same}, label %more, label %no"));
            w.label("more");
            w.ins(format!("%next = add nuw {usize} %i, 1"));
            let done = w.val(format!("icmp eq {usize} %next, %n"));
            w.ins(format!("br i1 {done}, label %yes, label %loop"));
            w.label("yes");
            w.ins("ret i1 true".to_string());
            w.label("no");
            w.ins("ret i1 false".to_string());
        }
        let _ = writeln!(
            self.fns,
            "\n; `==` on `[]{}`\ndefine internal i1 {name}(ptr %a, ptr %b, {usize} %n) {{\nstart:\n{}}}",
            self.tcx.ty_to_string(elem),
            w.out
        );
        name
    }

    fn eq_body(&mut self, w: &mut Writer, ty: Ty, span: Span) {
        let tcx = self.tcx;
        let usize = format!("i{}", self.ptr_bits());
        let align = self.layout(ty, span).align;
        let repr = self.repr(ty, span);
        match tcx.kind(ty) {
            _ if repr == Repr::Zst => w.ins("ret i1 true".to_string()),
            // By what it points to.
            TyKind::Ref(_, pointee) => match tcx.kind(pointee) {
                TyKind::Str | TyKind::Slice(_) => {
                    let elem = match tcx.kind(pointee) {
                        TyKind::Slice(elem) => elem,
                        _ => tcx.int(IntTy::unsigned(8)),
                    };
                    let fat = format!("{{ ptr, {usize} }}");
                    let mut parts = vec![];
                    for side in ["%a", "%b"] {
                        let p = w.val(format!("load {fat}, ptr {side}, align {align}"));
                        let ptr = w.val(format!("extractvalue {fat} {p}, 0"));
                        let len = w.val(format!("extractvalue {fat} {p}, 1"));
                        parts.push((ptr, len));
                    }
                    let same_len = w.val(format!("icmp eq {usize} {}, {}", parts[0].1, parts[1].1));
                    w.ins(format!("br i1 {same_len}, label %elems, label %no"));
                    w.label("elems");
                    let elems = self.elems_eq_fn(elem, span);
                    let r = w.val(format!(
                        "call i1 {elems}(ptr {}, ptr {}, {usize} {})",
                        parts[0].0, parts[1].0, parts[0].1
                    ));
                    w.ins(format!("ret i1 {r}"));
                    w.label("no");
                    w.ins("ret i1 false".to_string());
                }
                TyKind::Dyn(_) => {
                    self.unsupported(span, "comparing `dyn` values");
                    w.ins("ret i1 false".to_string());
                }
                _ => {
                    let a = w.val(format!("load ptr, ptr %a, align {align}"));
                    let b = w.val(format!("load ptr, ptr %b, align {align}"));
                    let eq = self.eq_fn(pointee, span);
                    let r = w.val(format!("call i1 {eq}(ptr {a}, ptr {b})"));
                    w.ins(format!("ret i1 {r}"));
                }
            },
            _ if let Repr::Scalar(scalar) = repr => {
                let mem = scalar.mem(self.ptr_bits());
                let a = w.val(format!("load {mem}, ptr %a, align {align}"));
                let b = w.val(format!("load {mem}, ptr %b, align {align}"));
                let r = match scalar {
                    Scalar::Float(_) => w.val(format!("fcmp oeq {mem} {a}, {b}")),
                    // A raw pointer to a slice, or a `dyn`: address and length, or vtable.
                    Scalar::FatPtr | Scalar::DynPtr => {
                        let mut same = vec![];
                        let meta = scalar.meta_llvm(self.ptr_bits());
                        for (i, ty) in [(0, "ptr"), (1, meta.as_str())] {
                            let x = w.val(format!("extractvalue {mem} {a}, {i}"));
                            let y = w.val(format!("extractvalue {mem} {b}, {i}"));
                            same.push(w.val(format!("icmp eq {ty} {x}, {y}")));
                        }
                        w.val(format!("and i1 {}, {}", same[0], same[1]))
                    }
                    Scalar::Bool | Scalar::Int { .. } | Scalar::Ptr => {
                        w.val(format!("icmp eq {mem} {a}, {b}"))
                    }
                };
                w.ins(format!("ret i1 {r}"));
            }
            TyKind::Array(elem, n) => {
                let elems = self.elems_eq_fn(elem, span);
                let r = w.val(format!("call i1 {elems}(ptr %a, ptr %b, {usize} {n})"));
                w.ins(format!("ret i1 {r}"));
            }
            TyKind::Tuple(tys) => {
                let offsets = self.layout(ty, span).field_offsets.clone();
                let r = self.fields_eq(w, &tys, &offsets, span);
                w.ins(format!("ret i1 {r}"));
            }
            TyKind::Adt(_) => {
                let Ok(adt) = tcx.adt_fields(ty, span) else {
                    self.failed = true;
                    w.ins("ret i1 false".to_string());
                    return;
                };
                let layout = self.layout(ty, span);
                match &*adt {
                    AdtFields::Struct(fields) => {
                        let tys: Vec<Ty> = fields.iter().map(|f| f.ty).collect();
                        let r = self.fields_eq(w, &tys, &layout.field_offsets, span);
                        w.ins(format!("ret i1 {r}"));
                    }
                    // The variants, then their fields.
                    AdtFields::Enum(info) => {
                        let Some(tag) = self.tag_info(ty, span) else {
                            w.ins("ret i1 false".to_string());
                            return;
                        };
                        let bits = tag.repr_bits;
                        let a = tag.read(w, "%a");
                        let b = tag.read(w, "%b");
                        let same = w.val(format!("icmp eq i{bits} {a}, {b}"));
                        w.ins(format!("br i1 {same}, label %variant, label %no"));
                        w.label("variant");
                        let cases: Vec<String> = (0..info.variants.len())
                            .map(|i| {
                                let discr = super::int_lit(&info.variants[i].discr, bits);
                                format!("i{bits} {discr}, label %v{i}")
                            })
                            .collect();
                        w.ins(format!(
                            "switch i{bits} {a}, label %bad [{}]",
                            cases.join(" ")
                        ));
                        for (i, variant) in info.variants.iter().enumerate() {
                            w.label(&format!("v{i}"));
                            let tys: Vec<Ty> = variant.fields.iter().map(|f| f.ty).collect();
                            let r = self.fields_eq(w, &tys, &layout.variant_offsets[i], span);
                            w.ins(format!("ret i1 {r}"));
                        }
                        w.label("bad");
                        w.ins("unreachable".to_string());
                        w.label("no");
                        w.ins("ret i1 false".to_string());
                    }
                }
            }
            _ => {
                self.unsupported(span, &format!("comparing `{}`s", tcx.ty_to_string(ty)));
                w.ins("ret i1 false".to_string());
            }
        }
    }

    /// Whether every field of `tys`, at `offsets` from `%a` and `%b`, is equal: an `i1`.
    fn fields_eq(&mut self, w: &mut Writer, tys: &[Ty], offsets: &[u64], span: Span) -> String {
        let usize = format!("i{}", self.ptr_bits());
        let mut all = "true".to_string();
        for (&ty, &offset) in tys.iter().zip(offsets) {
            if self.repr(ty, span) == Repr::Zst {
                continue;
            }
            let eq = self.eq_fn(ty, span);
            let a = w.offset("%a", offset, &usize);
            let b = w.offset("%b", offset, &usize);
            let same = w.val(format!("call i1 {eq}(ptr {a}, ptr {b})"));
            all = if all == "true" {
                same
            } else {
                w.val(format!("and i1 {all}, {same}"))
            };
        }
        all
    }
}
