//! Vtables: one read-only global per type and trait that a pointer to a `dyn` of the trait
//! is made from. The [header](VTABLE_HEADER) comes first (the type's
//! [descriptor](DESCRIPTOR_HEADER), drop glue, size, and alignment), then a pointer to the type's vtable for each of the trait's
//! supertraits, then a pointer to each of the trait's
//! [`vtable_methods`](crate::tcx::TyCtxt::vtable_methods), a pointer to the value of each
//! of its [`vtable_consts`](crate::tcx::TyCtxt::vtable_consts), and the offset of each of
//! its [`vtable_fields`](crate::tcx::TyCtxt::vtable_fields). Each slot is pointer-sized.

use std::fmt::Write as _;

use crate::{
    codegen::Cx,
    hir::DefId,
    span::Span,
    symbol::Symbol,
    tcx::{DESCRIPTOR_HEADER, VTABLE_HEADER, VirtualSlot},
    ty::{Instance, Ty},
};

impl Cx<'_, '_> {
    /// The global holding `ty`'s vtable for the trait `tr`, made the first time it's
    /// needed, along with the functions it points to.
    pub(super) fn vtable(&mut self, ty: Ty, tr: &Instance, span: Span) -> String {
        // The same for any `<Item = ..>`, which only says what the type's impl does.
        let tr = &tr.without_bindings();
        let key = (ty, tr.clone());
        if let Some(name) = self.vtables.get(&key) {
            return name.clone();
        }
        let tcx = self.tcx;
        let what = format!("{} for {}", tcx.instance_name(tr), tcx.ty_to_string(ty));
        let name = self.unique_name(&format!("ochre:vtable:{what}"));
        self.vtables.insert(key, name.clone());

        let usize = format!("i{}", self.ptr_bits());
        let layout = self.layout(ty, span);
        let drop = if tcx.needs_drop(ty, span) {
            self.drop_fn(ty, span)
        } else {
            "null".to_string()
        };
        let descriptor = self.descriptor(ty, span);
        let mut slots = vec![
            format!("ptr {descriptor}"),
            format!("ptr {drop}"),
            format!("{usize} {}", layout.size),
            format!("{usize} {}", layout.align),
        ];
        debug_assert_eq!(slots.len(), VTABLE_HEADER);
        match tcx.direct_supertraits(tr, ty) {
            Ok(supers) => {
                for s in &supers {
                    let vtable = self.vtable(ty, s, span);
                    slots.push(format!("ptr {vtable}"));
                }
            }
            Err(_) => self.failed = true,
        }
        match tcx.vtable_entries(ty, tr, span) {
            Ok(methods) => {
                for method in &methods {
                    let (f, _) = self.fn_ref(method, span);
                    slots.push(format!("ptr {f}"));
                }
            }
            Err(_) => self.failed = true,
        }
        // Each constant of a run-time type: a pointer to its value.
        match tcx.vtable_consts(tr, ty) {
            Ok(consts) => {
                for item in consts {
                    let global = self
                        .vtable_const(ty, tr, item, span)
                        .unwrap_or_else(|| "null".to_string());
                    slots.push(format!("ptr {global}"));
                }
            }
            Err(_) => self.failed = true,
        }
        // Each field: its offset in the value.
        let fields = tcx.vtable_fields(tr.def).len();
        if fields > 0 {
            let start = tcx.vtable_fields_start(tr, ty).unwrap_or_else(|_| {
                self.failed = true;
                0
            });
            for slot in start..start + fields {
                let slot = VirtualSlot { path: vec![], slot };
                let offset = tcx
                    .dyn_field_offset(ty, tr, &slot, span)
                    .unwrap_or_else(|_| {
                        self.failed = true;
                        0
                    });
                slots.push(format!("{usize} {offset}"));
            }
        }
        let tys: Vec<&str> = slots
            .iter()
            .map(|s| s.split(' ').next().expect("a typed slot"))
            .collect();
        let _ = writeln!(
            self.globals,
            "{name} = private constant {{ {} }} {{ {} }}, align {}",
            tys.join(", "),
            slots.join(", "),
            self.ptr_bits() / 8
        );
        name
    }

    /// The LLVM type of a type descriptor's fields before its entries (see
    /// [`DESCRIPTOR_HEADER`]), with the entries as a zero-length array after them: for
    /// reaching the fields of any descriptor.
    pub(super) fn descriptor_ty(&self) -> String {
        let usize = format!("i{}", self.ptr_bits());
        format!(
            "{{ i64, i64, ptr, {usize}, {usize}, {usize}, {usize}, [0 x {{ i64, i64, ptr }}] }}"
        )
    }

    /// The global holding `ty`'s type descriptor (see [`DESCRIPTOR_HEADER`]), made the
    /// first time it's needed, along with the vtables its entries point to.
    pub(super) fn descriptor(&mut self, ty: Ty, span: Span) -> String {
        if let Some(name) = self.descriptors.get(&ty) {
            return name.clone();
        }
        let tcx = self.tcx;
        let name = self.unique_name(&format!("ochre:type:{}", tcx.ty_to_string(ty)));
        self.descriptors.insert(ty, name.clone());

        let usize = format!("i{}", self.ptr_bits());
        let halves = |hash: u128| (hash as u64 as i64, (hash >> 64) as u64 as i64);
        let (lo, hi) = halves(tcx.type_hash(ty));
        let type_name = Symbol::new(&tcx.ty_to_string(ty));
        let name_global = self.str_global(type_name);
        let layout = self.layout(ty, span);
        let queries = tcx.queries(ty, span).unwrap_or_else(|_| {
            self.failed = true;
            vec![]
        });
        let mut entries = vec![];
        for (tr, key) in &queries {
            let vtable = self.vtable(ty, tr, span);
            let (lo, hi) = halves(*key);
            entries.push(format!(
                "{{ i64, i64, ptr }} {{ i64 {lo}, i64 {hi}, ptr {vtable} }}"
            ));
        }
        let fields = [
            format!("i64 {lo}"),
            format!("i64 {hi}"),
            format!("ptr {name_global}"),
            format!("{usize} {}", type_name.as_str().len()),
            format!("{usize} {}", layout.size),
            format!("{usize} {}", layout.align),
            format!("{usize} {}", entries.len()),
        ];
        debug_assert_eq!(fields.len(), DESCRIPTOR_HEADER);
        let n = entries.len();
        let _ = writeln!(
            self.globals,
            "{name} = private constant {{ i64, i64, ptr, {usize}, {usize}, {usize}, {usize}, [{n} x {{ i64, i64, ptr }}] }} \
             {{ {}, [{n} x {{ i64, i64, ptr }}] [{}] }}, align 8",
            fields.join(", "),
            entries.join(", ")
        );
        name
    }

    /// A read-only global holding the value `ty`'s impl of `tr` gives the trait's
    /// associated constant `item`, for its vtable slot.
    fn vtable_const(&mut self, ty: Ty, tr: &Instance, item: DefId, span: Span) -> Option<String> {
        let Ok((inst, value, const_ty)) = self.tcx.vtable_const_value(ty, tr, item, span) else {
            self.failed = true;
            return None;
        };
        self.const_global(&value, const_ty, &inst, span)
    }
}
