//! Drop glue: one function per type that needs dropping, which drops a value of it in
//! memory as the evaluator does while compiling. The type's own `drop` runs first, if it
//! has a `Drop` impl, and then its fields are dropped in order: an enum's are those of the
//! variant it holds, and an array's are its elements.
//!
//! A MIR [`Drop`](crate::mir::TerminatorKind::Drop) always drops all of a value that's
//! there ([drop elaboration](crate::mir::drops) saw to that), so the glue doesn't check.

use std::fmt::Write as _;

use crate::{
    ast::Mutability,
    codegen::{Cx, Emit, Writer},
    span::Span,
    tcx::AdtFields,
    ty::{Ty, TyKind},
};

impl Cx<'_, '_> {
    /// The function `void (ptr %p)` that drops the `ty` at `%p`, made the first time it's
    /// needed. Only for a type that [needs dropping](crate::tcx::TyCtxt::needs_drop).
    pub(super) fn drop_fn(&mut self, ty: Ty, span: Span) -> String {
        if let Some(name) = self.drop_fns.get(&ty) {
            return name.clone();
        }
        let name = self.unique_name(&format!("ochre:drop:{}", self.tcx.ty_to_string(ty)));
        self.drop_fns.insert(ty, name.clone());
        let mut w = Writer::default();
        self.drop_body(&mut w, ty, span);
        w.ins("ret void".to_string());
        let _ = writeln!(
            self.fns,
            "\n; drop `{}`\ndefine internal void {name}(ptr %p) {{\nstart:\n{}}}",
            self.tcx.ty_to_string(ty),
            w.out
        );
        name
    }

    /// Drops the `ty` at `%p`, ending in a block that goes on (no `ret` yet).
    fn drop_body(&mut self, w: &mut Writer, ty: Ty, span: Span) {
        let tcx = self.tcx;
        let usize = format!("i{}", self.ptr_bits());
        // Its own `drop` first, given `&mut` to it.
        if tcx.has_drop_impl(ty, span) {
            match tcx.drop_method(ty, span) {
                Ok(Some(inst)) => {
                    let (name, _) = self.fn_ref(&inst, span);
                    let receiver = tcx.intern(TyKind::Ref(Mutability::Mut, ty));
                    let abi = self.fn_abi(&[receiver], tcx.types.unit, false, span);
                    w.ins(format!("call {} {name}(ptr %p)", abi.ret()));
                }
                Ok(None) => {}
                Err(_) => self.failed = true,
            }
        }
        let layout = self.layout(ty, span);
        match tcx.kind(ty) {
            TyKind::Tuple(tys) => self.drop_fields(w, &tys, &layout.field_offsets, span),
            TyKind::Array(elem, n) if n > 0 && tcx.needs_drop(elem, span) => {
                let size = self.layout(elem, span).size;
                let drop = self.drop_fn(elem, span);
                w.ins("br label %loop".to_string());
                w.label("loop");
                w.ins(format!("%i = phi {usize} [ 0, %start ], [ %next, %loop ]"));
                let offset = w.val(format!("mul nuw {usize} %i, {size}"));
                let p = w.val(format!(
                    "getelementptr inbounds i8, ptr %p, {usize} {offset}"
                ));
                w.ins(format!("call void {drop}(ptr {p})"));
                w.ins(format!("%next = add nuw {usize} %i, 1"));
                let done = w.val(format!("icmp eq {usize} %next, {n}"));
                w.ins(format!("br i1 {done}, label %done, label %loop"));
                w.label("done");
            }
            TyKind::Adt(_) => {
                let Ok(adt) = tcx.adt_fields(ty, span) else {
                    self.failed = true;
                    return;
                };
                match &*adt {
                    AdtFields::Struct(fields) => {
                        let tys: Vec<Ty> = fields.iter().map(|f| f.ty).collect();
                        self.drop_fields(w, &tys, &layout.field_offsets, span);
                    }
                    // The variant's fields, by its tag; variants with nothing to drop skip it.
                    AdtFields::Enum(info) => {
                        let needing: Vec<usize> = (0..info.variants.len())
                            .filter(|&i| {
                                info.variants[i]
                                    .fields
                                    .iter()
                                    .any(|f| tcx.needs_drop(f.ty, span))
                            })
                            .collect();
                        if needing.is_empty() {
                            return;
                        }
                        let Some(tag) = self.tag_info(ty, span) else {
                            return;
                        };
                        let bits = tag.repr_bits;
                        let tag = tag.read(w, "%p");
                        let cases: Vec<String> = needing
                            .iter()
                            .map(|&i| {
                                let discr = super::int_lit(&info.variants[i].discr, bits);
                                format!("i{bits} {discr}, label %v{i}")
                            })
                            .collect();
                        w.ins(format!(
                            "switch i{bits} {tag}, label %done [{}]",
                            cases.join(" ")
                        ));
                        for &i in &needing {
                            w.label(&format!("v{i}"));
                            let tys: Vec<Ty> =
                                info.variants[i].fields.iter().map(|f| f.ty).collect();
                            self.drop_fields(w, &tys, &layout.variant_offsets[i], span);
                            w.ins("br label %done".to_string());
                        }
                        w.label("done");
                    }
                }
            }
            _ => {}
        }
    }

    /// Drops each field of `tys` at `offsets` from `%p` that needs it, in order.
    fn drop_fields(&mut self, w: &mut Writer, tys: &[Ty], offsets: &[u64], span: Span) {
        let usize = format!("i{}", self.ptr_bits());
        for (&ty, &offset) in tys.iter().zip(offsets) {
            if !self.tcx.needs_drop(ty, span) {
                continue;
            }
            let drop = self.drop_fn(ty, span);
            let p = w.offset("%p", offset, &usize);
            w.ins(format!("call void {drop}(ptr {p})"));
        }
    }
}
