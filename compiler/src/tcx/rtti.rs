//! Run-time type information: what a `dyn` can be asked about the type of the value it
//! points to, with `@downcast`, `@dyn_cast`, `@typename_of`, and `@same_type`.
//!
//! Each type a vtable is made for has a *type descriptor*, which the first slot of each of
//! its vtables points to. In order:
//!
//! | field | type | what |
//! |---|---|---|
//! | hash | `u64`, `u64` | [`type_hash`](TyCtxt::type_hash): the same wherever the type is compiled |
//! | name | `&str` | what `@typename` says of the type |
//! | size, align | `usize`, `usize` | |
//! | count | `usize` | how many entries follow |
//! | entries | `u64`, `u64`, `ptr` | for each `#[queryable]` trait the type implements, its [key](TyCtxt::impl_query_key) and the type's vtable for it |
//!
//! `@downcast(S, d)` compares `d`'s descriptor with `S`'s: the same address, or else the
//! same hash, as a driver loaded on its own has its own copy. `@dyn_cast(dyn B, d)` looks
//! for `B`'s key among `d`'s entries.
//!
//! A trait opts in to being looked for with `#[queryable]`, so other traits' vtables aren't
//! made for every type in case they're asked for. A `#[queryable]` trait has no `<..>`
//! parameters: a type could implement it for endlessly many, which no table can list.
//!
//! While compiling, a `dyn`'s vtable knows its type (see
//! [`AllocKind::Vtable`](crate::eval::AllocKind)), so the same questions are answered from
//! that, with no descriptor.

use std::rc::Rc;

use crate::{
    diagnostics::{Diag, ErrorReported},
    eval::{self, Value},
    hir::{DefId, DefKind},
    span::Span,
    tcx::{AdtFields, LangItem, TyCtxt},
    ty::{Instance, Ty, TyKind},
};

/// The fields of a type descriptor before its entries (see the [module docs](self)), each
/// counted as one: the hash's two halves, the name's pointer and length, size, align, and
/// the count.
pub const DESCRIPTOR_HEADER: usize = 7;

/// A 128-bit hash of `s`, the same on every host: FNV-1a, then mixed so every bit depends
/// on every byte (FNV alone leaves the high bits of short strings' hashes alike).
fn stable_hash(s: &str) -> u128 {
    const OFFSET: u128 = 0x6c62_272e_07bb_0142_62b8_2175_6295_c58d;
    const PRIME: u128 = 0x0000_0000_0100_0000_0000_0000_0000_013b;
    const MIX: u128 = 0x9e37_79b9_7f4a_7c15_f39c_c060_5ced_c835;
    let mut hash = s
        .bytes()
        .fold(OFFSET, |hash, b| (hash ^ u128::from(b)).wrapping_mul(PRIME));
    for shift in [67, 59, 71] {
        hash ^= hash >> shift;
        hash = hash.wrapping_mul(MIX);
    }
    hash
}

impl TyCtxt<'_> {
    /// Whether the trait `tr` is marked `#[queryable]`: `@dyn_cast` can look for it.
    pub fn is_queryable(&self, tr: DefId) -> bool {
        self.hir
            .def(tr)
            .attrs
            .iter()
            .any(|attr| attr.name.symbol.as_str() == "queryable")
    }

    /// The `#[queryable]` traits (those without `<..>` parameters, which
    /// [`check_queryable`](Self::check_queryable) reports).
    fn queryable_traits(&self) -> Vec<DefId> {
        self.hir
            .defs
            .iter_enumerated()
            .filter(|&(def, d)| {
                matches!(d.kind, DefKind::Trait(_))
                    && self.is_queryable(def)
                    && self.adt_generics(def).is_empty()
                    && self.captures(def).is_empty()
            })
            .map(|(def, _)| def)
            .collect()
    }

    /// Reports each `#[queryable]` trait with `<..>` parameters (or that captures some of
    /// a function's), and each `#[queryable]` that isn't on a trait.
    pub(super) fn check_queryable(&self) {
        for (def, d) in self.hir.defs.iter_enumerated() {
            let Some(attr) = d
                .attrs
                .iter()
                .find(|attr| attr.name.symbol.as_str() == "queryable")
            else {
                continue;
            };
            if !matches!(d.kind, DefKind::Trait(_)) {
                self.dcx
                    .emit(Diag::error("only a trait can be `#[queryable]`").primary(attr.span, ""));
            } else if !self.adt_generics(def).is_empty() || !self.captures(def).is_empty() {
                self.dcx.emit(
                    Diag::error(format!("`#[queryable]` trait `{}` has `<..>` parameters", self.def_name(def)))
                        .primary(attr.span, "")
                        .secondary(d.name.map_or(d.span, |n| n.span), "")
                        .note("a type could implement it for endlessly many, and its type descriptor can't list them all"),
                );
            }
        }
    }

    /// The hash of `ty` that type descriptors hold: of its name, so it's the same for the
    /// type in every program it's compiled into.
    pub fn type_hash(&self, ty: Ty) -> u128 {
        stable_hash(&format!("type {}", self.ty_to_string(ty)))
    }

    /// The associated constants of `tr` and its supertraits that are only known while
    /// compiling, like `const Item: type`, with `Self` as `self_ty`, in the order of
    /// [`supertrait_paths`](Self::supertrait_paths): what a `dyn` of `tr` must say.
    pub fn comptime_consts(&self, tr: &Instance, self_ty: Ty) -> Result<Vec<DefId>, ErrorReported> {
        let mut consts = vec![];
        for (t, _) in self.supertrait_paths(tr, self_ty)? {
            let DefKind::Trait(def) = &self.hir.def(t.def).kind else {
                unreachable!("a supertrait is a trait");
            };
            for &item in &def.items {
                if matches!(self.hir.def(item).kind, DefKind::AssocConst { .. })
                    && self.is_comptime_only(eval::assoc_const_ty(
                        self,
                        &self.trait_item_instance(&t, item, Some(self_ty)),
                    )?)
                {
                    consts.push(item);
                }
            }
        }
        Ok(consts)
    }

    /// The key a type descriptor's entry for `tr` has: of its name, and what `values` say
    /// its [`comptime_consts`](Self::comptime_consts) are, in order. An impl of `Iterator`
    /// whose `Item` is `u8` is found by asking for `dyn Iterator<Item = u8>`.
    fn query_key(&self, tr: &Instance, values: &[(DefId, Value)]) -> u128 {
        let mut key = format!("trait {}", self.instance_name(&tr.without_bindings()));
        for (item, value) in values {
            let name = self
                .hir
                .def(*item)
                .name
                .expect("an associated constant is named")
                .symbol;
            key += &format!(" {name} = {}", self.value_to_string(value));
        }
        stable_hash(&key)
    }

    /// The key `@dyn_cast(dyn tr, ..)` looks for (see [`query_key`](Self::query_key)), with
    /// `dyn_ty` the `dyn`.
    pub fn dyn_query_key(&self, tr: &Instance, dyn_ty: Ty) -> Result<u128, ErrorReported> {
        let mut values = vec![];
        for item in self.comptime_consts(tr, dyn_ty)? {
            let Some((_, value)) = tr.bindings.iter().find(|(d, _)| *d == item) else {
                // Reported where the `dyn` was made.
                return Err(ErrorReported);
            };
            values.push((item, value.clone()));
        }
        Ok(self.query_key(tr, &values))
    }

    /// The key of the entry for `ty`'s impl of `tr` in `ty`'s type descriptor (see
    /// [`query_key`](Self::query_key)).
    pub fn impl_query_key(&self, ty: Ty, tr: &Instance, span: Span) -> Result<u128, ErrorReported> {
        let mut values = vec![];
        for item in self.comptime_consts(tr, ty)? {
            let value = self
                .bound_value(ty, tr, item, span)?
                .expect("an impl of a trait has all its constants");
            values.push((item, value));
        }
        Ok(self.query_key(tr, &values))
    }

    /// The `#[queryable]` traits `ty` implements, each with its key: the entries of its
    /// type descriptor.
    pub fn queries(&self, ty: Ty, span: Span) -> Result<Vec<(Instance, u128)>, ErrorReported> {
        let mut entries = vec![];
        for def in self.queryable_traits() {
            let tr = Instance::mono(def);
            if self.implements(ty, &tr, span)? {
                let key = self.impl_query_key(ty, &tr, span)?;
                entries.push((tr, key));
            }
        }
        Ok(entries)
    }

    /// `Option<inner>`, with `core`'s `Option`.
    pub fn option_ty(&self, inner: Ty, span: Span) -> Result<Ty, ErrorReported> {
        let Some(def) = self.lang_item(LangItem::Option) else {
            self.dcx.emit_once(
                Diag::error("`core` has no `#[lang(option)]` enum")
                    .primary(span, "")
                    .note("`@downcast` and `@dyn_cast` give an `Option`"),
            );
            return Err(ErrorReported);
        };
        Ok(self.intern(TyKind::Adt(Instance {
            generics: Rc::new([Value::Type(inner)]),
            ..Instance::mono(def)
        })))
    }

    /// The indices of `Some` and `None` in `option`, an `Option<T>`.
    pub fn option_variants(&self, option: Ty, span: Span) -> Result<(u32, u32), ErrorReported> {
        let fields = self.adt_fields(option, span)?;
        let AdtFields::Enum(e) = &*fields else {
            unreachable!("`#[lang(option)]` is an enum");
        };
        let index = |name: &str| {
            let i = e
                .variants
                .iter()
                .position(|v| v.name.symbol.as_str() == name)
                .expect("`Option` has `Some` and `None`");
            u32::try_from(i).expect("fewer than 2^32 variants")
        };
        Ok((index("Some"), index("None")))
    }
}
