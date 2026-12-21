//! Sizes and alignments.
//!
//! The layout of structs, tuples, and enums is unspecified, so the compiler may change it. Today a
//! struct's fields are placed in decreasing order of alignment, which leaves the least
//! padding, and an enum is a tag (the discriminant) followed by the largest variant's
//! fields, placed the same way. `#[repr(C)]` keeps fields in the order written, each at the
//! next offset aligned for it, as C does: for hardware structures and foreign code.
//!
//! An enum may have no tag, if its largest variant holds a scalar with values it never
//! takes, its [`Niche`]: null for a reference or function pointer, 2 to 255 for a `bool`,
//! past `0x10FFFF` for a `char`, discriminants an enum never has, or the values a pattern
//! type, `T is P`, leaves out (the largest gap between its ranges). Its other variants
//! are those values, stored there, with their fields before or after it. This is promised
//! for an enum with one variant holding data and others holding none, if the data has
//! enough free values: they're the first free values, in the order the variants are
//! declared. So `Option<&T>` and `Option<fn()>` are pointers, `None` being null, and
//! `Option<u32 is ..=0xFFFF_FFFE>` is 4 bytes, `None` being `0xFFFF_FFFF`. Integers have no
//! niche: the bits past an odd width are as C's `_BitInt` leaves them, so neither does a
//! pattern type over one (`Option<u24 is ..=5>` is 8 bytes). An enum
//! with `#[repr(C)]` or a representation given (`enum E: u8`) always has a tag.
//!
//! Integers are laid out as the target's C ABI lays out `_BitInt(N)`, so they can be passed
//! to C. On x86-64 one of up to 64 bits takes the next power-of-two number of bytes and is
//! aligned to its size: `u3` is 1 byte, `u24` is 4, `u48` is 8. A wider one takes whole
//! 8-byte chunks, aligned to 8: `u65` is 16 bytes, `u129` is 24. The exception is 128 bits,
//! which is C's `__int128` (as in Rust): 16 bytes, aligned to 16. (`_BitInt(128)` is
//! aligned to only 8.)

use std::rc::Rc;

use num_bigint::BigInt;

use crate::{
    diagnostics::{Diag, ErrorReported},
    hir::{AttrArgs, DefId, DefKind, ExprKind, IntTy},
    span::Span,
    tcx::{AdtFields, EnumInfo, FieldInfo, QueryKind, TyCtxt},
    ty::{Ty, TyKind},
};

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Layout {
    pub size: u64,
    pub align: u64,
    /// For a struct, each field's offset, in the order the fields are declared.
    pub field_offsets: Vec<u64>,
    /// For an enum, each variant's field offsets, from the start of the enum.
    pub variant_offsets: Vec<Vec<u64>>,
    /// For an enum, how the variant a value holds is told.
    pub tag: TagEncoding,
    /// Values a scalar in it never holds, which an enum holding it can use to tell its
    /// variants apart: the one with the most free values.
    pub niche: Option<Niche>,
}

/// How an enum's value says which variant it holds.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum TagEncoding {
    /// A tag at offset 0 holds the discriminant, an integer of the enum's representation
    /// type.
    Direct,
    /// No tag: the variant `dataful` holds a scalar with values it never takes (`niche`, as
    /// it is in that variant), and each other variant, in the order declared, is one of
    /// them stored there, starting with `first`. Anything else there means `dataful`.
    Niche {
        dataful: u32,
        niche: Niche,
        first: u128,
    },
}

/// A scalar's values that it never holds: those outside `valid_start..=valid_end`, which
/// wraps around past the largest. The values are the scalar's bytes read as an unsigned
/// integer of `size` bytes.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Niche {
    pub offset: u64,
    pub size: u64,
    pub valid_start: u128,
    pub valid_end: u128,
}

impl Niche {
    fn new(offset: u64, size: u64, valid_start: u128, valid_end: u128) -> Niche {
        Niche {
            offset,
            size,
            valid_start,
            valid_end,
        }
    }

    /// The largest value of its size, where values wrap around.
    pub fn mask(&self) -> u128 {
        largest(self.size)
    }

    /// How many values it never holds.
    pub fn available(&self) -> u128 {
        self.valid_start
            .wrapping_sub(self.valid_end)
            .wrapping_sub(1)
            & self.mask()
    }

    /// Takes `count` of its free values, those just after the valid ones: the first of
    /// them, and what's left, in which they're valid.
    fn reserve(&self, count: u128) -> Option<(u128, Niche)> {
        if count == 0 || self.available() < count {
            return None;
        }
        let mask = self.mask();
        let first = self.valid_end.wrapping_add(1) & mask;
        let valid_end = self.valid_end.wrapping_add(count) & mask;
        Some((
            first,
            Niche {
                valid_end,
                ..self.clone()
            },
        ))
    }

    fn at(&self, offset: u64) -> Niche {
        Niche {
            offset: self.offset + offset,
            ..self.clone()
        }
    }
}

/// The largest unsigned integer of `size` bytes (at most 16).
fn largest(size: u64) -> u128 {
    if size >= 16 {
        u128::MAX
    } else {
        (1 << (size * 8)) - 1
    }
}

/// The niche of a pattern type over a scalar of `bits` bits, `size` bytes: its valid
/// values run around the circle of them from just after the largest gap between
/// `ranges` (sorted, disjoint, not all of them) to just before it. Values are stored
/// as their bits, so a signed one's are its value mod 2^`bits`.
fn pattern_niche(size: u64, bits: u16, ranges: &[(BigInt, BigInt)]) -> Niche {
    let modulus = BigInt::from(1) << usize::from(bits);
    let (first, last) = (&ranges[0], &ranges[ranges.len() - 1]);
    // Gaps as (first value, how many), the one through the largest value first.
    let mut gaps = vec![(&last.1 + 1, &modulus - (&last.1 - &first.0) - 1)];
    for pair in ranges.windows(2) {
        gaps.push((&pair[0].1 + 1, &pair[1].0 - &pair[0].1 - 1));
    }
    let mut largest_gap = gaps.swap_remove(0);
    for gap in gaps {
        if gap.1 > largest_gap.1 {
            largest_gap = gap;
        }
    }
    let (start, len) = largest_gap;
    let raw = |v: BigInt| -> u128 {
        let v = ((v % &modulus) + &modulus) % &modulus;
        u128::try_from(v).expect("a scalar's bits fit in a u128")
    };
    // Valid from just after the gap to just before it.
    let valid_start = raw(&start + &len);
    let valid_end = raw(start - 1);
    Niche::new(0, size, valid_start, valid_end)
}

/// The one of `niches` with the most free values; the first of those that tie.
fn best_niche(niches: impl IntoIterator<Item = Niche>) -> Option<Niche> {
    niches
        .into_iter()
        .fold(None, |best: Option<Niche>, n| match best {
            Some(b) if b.available() >= n.available() => Some(b),
            _ if n.available() > 0 => Some(n),
            best => best,
        })
}

impl Layout {
    fn new(size: u64, align: u64) -> Layout {
        Layout {
            size,
            align,
            field_offsets: vec![],
            variant_offsets: vec![],
            tag: TagEncoding::Direct,
            niche: None,
        }
    }

    fn scalar(size: u64) -> Layout {
        Layout::new(size, size.clamp(1, 16))
    }

    /// A scalar of `size` bytes that only holds `valid_start..=valid_end`.
    fn scalar_with_niche(size: u64, valid_start: u128, valid_end: u128) -> Layout {
        Layout {
            niche: Some(Niche::new(0, size, valid_start, valid_end)),
            ..Layout::scalar(size)
        }
    }
}

fn align_up(offset: u64, align: u64) -> u64 {
    offset.next_multiple_of(align)
}

impl TyCtxt<'_> {
    /// The size and alignment of `ty`. `span` is where it's needed, for errors.
    pub fn layout_of(&self, ty: Ty, span: Span) -> Result<Rc<Layout>, ErrorReported> {
        self.query(&self.layout_cache, ty, QueryKind::Layout(ty), span, || {
            self.compute_layout(ty, span).map(Rc::new)
        })
    }

    /// As C lays out `_BitInt(N)` on the target, except that 128 bits is `__int128`.
    pub fn int_layout(&self, int: IntTy) -> Layout {
        let bits = self.int_bits(int);
        let bytes = u64::from(bits).div_ceil(8);
        let chunk = self.target.bitint_chunk;
        if bytes <= chunk || bits == 128 {
            Layout::scalar(bytes.next_power_of_two())
        } else {
            Layout::new(align_up(bytes, chunk), chunk)
        }
    }

    /// Whether `def` has `#[repr(C)]`, asking for its fields in the order written.
    fn is_repr_c(&self, def: DefId) -> bool {
        self.hir.def(def).attrs.iter().any(|attr| {
            attr.name.symbol.as_str() == "repr"
                && matches!(&attr.args, AttrArgs::List(args) if args.iter().any(|&arg| {
                    matches!(self.hir.expr(arg).kind, ExprKind::Name(name, _) if name.symbol.as_str() == "C")
                }))
        })
    }

    fn ptr_layout(&self) -> Layout {
        Layout::scalar(u64::from(self.target.ptr_bits / 8))
    }

    /// Whether a pointer to `ty` carries extra data: a length for slices and `str`, a
    /// vtable for `dyn Trait`.
    pub fn is_unsized(&self, ty: Ty) -> bool {
        matches!(
            self.kind(ty),
            TyKind::Str | TyKind::Slice(_) | TyKind::Dyn(_)
        )
    }

    /// Whether values of `ty` only exist while compiling, so they have no layout: types,
    /// traits, modules, builtins, untyped literals, and what holds them.
    pub fn is_comptime_only(&self, ty: Ty) -> bool {
        match self.kind(ty) {
            TyKind::Type
            | TyKind::Trait
            | TyKind::Module
            | TyKind::Builtin
            | TyKind::VariantCtor(..)
            | TyKind::Range(_)
            | TyKind::UntypedInt
            | TyKind::UntypedFloat => true,
            TyKind::Tuple(tys) => tys.iter().any(|&t| self.is_comptime_only(t)),
            TyKind::Array(t, _) => self.is_comptime_only(t),
            _ => false,
        }
    }

    fn compute_layout(&self, ty: Ty, span: Span) -> Result<Layout, ErrorReported> {
        let unsized_error = || {
            self.dcx.emit(
                Diag::error(format!(
                    "the size for values of type `{}` cannot be known at compilation time",
                    self.ty_to_string(ty)
                ))
                .code("E0277")
                .primary(span, "doesn't have a size known at compile-time")
                .help("use it behind a pointer, like `&str` or `*[T]`"),
            );
            ErrorReported
        };
        let comptime_only = |what: &str| {
            self.dcx.emit(
                Diag::error(format!(
                    "{what} only exist while compiling, so they have no size"
                ))
                .primary(span, ""),
            );
            ErrorReported
        };
        Ok(match self.kind(ty) {
            TyKind::Never | TyKind::FnDef(_) => Layout::new(0, 1),
            // Laid out like a struct: `.0`, `.1`, .. as its fields.
            TyKind::Tuple(tys) => {
                let fields: Vec<FieldInfo> = tys
                    .iter()
                    .enumerate()
                    .map(|(i, &ty)| FieldInfo {
                        name: crate::ast::Ident {
                            symbol: crate::symbol::Symbol::new(&i.to_string()),
                            span,
                        },
                        ty,
                        vis: crate::hir::Visibility::Public,
                        span,
                    })
                    .collect();
                self.struct_layout(&fields, false)?
            }
            TyKind::Bool => Layout::scalar_with_niche(1, 0, 1),
            TyKind::Char => Layout::scalar_with_niche(4, 0, 0x10_FFFF),
            TyKind::Int(int) => self.int_layout(int),
            // The base's layout, never holding what the pattern leaves out.
            TyKind::Pattern(base, ref ranges) => {
                let layout = Layout::clone(&*self.layout_of(base, span)?);
                let bits = match self.kind(base) {
                    TyKind::Int(int) => self.int_bits(int),
                    _ => 32,
                };
                // Not when the base has spare bits: they'd be free values too, which
                // nothing should have to keep clear.
                if u64::from(bits) != layout.size * 8 {
                    return Ok(layout);
                }
                Layout {
                    niche: Some(pattern_niche(layout.size, bits, ranges)),
                    ..layout
                }
            }
            // IEEE binary floats, aligned to their size as in the x86-64 and AArch64 ABIs
            // (`f128` too, like `__float128`).
            TyKind::Float(float) => Layout::scalar(u64::from(float.bits() / 8)),
            // Never null: a reference is to something, a function pointer to a function. A
            // raw pointer can be anything.
            TyKind::Ref(_, pointee) | TyKind::Ptr(_, pointee) => {
                let ptr = self.ptr_layout();
                let mut layout = if self.is_unsized(pointee) {
                    Layout::new(ptr.size * 2, ptr.align)
                } else {
                    ptr.clone()
                };
                if let TyKind::Ref(..) = self.kind(ty) {
                    layout.niche = Some(Niche::new(0, ptr.size, 1, largest(ptr.size)));
                }
                layout
            }
            TyKind::FnPtr(_) => {
                let size = self.ptr_layout().size;
                Layout::scalar_with_niche(size, 1, largest(size))
            }
            TyKind::Array(elem, len) => {
                let elem = self.layout_of(elem, span)?;
                let Some(size) = elem.size.checked_mul(len) else {
                    self.dcx.emit(
                        Diag::error(format!("the type `{}` is too big", self.ty_to_string(ty)))
                            .primary(span, ""),
                    );
                    return Err(ErrorReported);
                };
                Layout {
                    niche: if len > 0 { elem.niche.clone() } else { None },
                    ..Layout::new(size, elem.align)
                }
            }
            TyKind::Adt(inst) => {
                let mut layout = self.adt_layout(ty, &inst, span)?;
                // `#[align(N)]`: at least `N`, and so a size that's a multiple of it.
                if let Some(align) = self.align_attr(inst.def)
                    && align > layout.align
                {
                    layout.align = align;
                    layout.size = align_up(layout.size, align);
                }
                layout
            }
            TyKind::Str | TyKind::Slice(_) | TyKind::Dyn(_) => return Err(unsized_error()),
            TyKind::UntypedInt => {
                self.dcx.emit(
                    Diag::error("an integer literal has no size until it has a type")
                        .primary(span, "")
                        .help("give it a type, as in `let x: u32 = 5`"),
                );
                return Err(ErrorReported);
            }
            TyKind::UntypedFloat => {
                self.dcx.emit(
                    Diag::error("a float literal has no size until it has a type")
                        .primary(span, "")
                        .help("give it a type, as in `let x: f64 = 1.5`"),
                );
                return Err(ErrorReported);
            }
            TyKind::Type => return Err(comptime_only("types")),
            TyKind::Trait => return Err(comptime_only("traits")),
            TyKind::Module => return Err(comptime_only("modules")),
            TyKind::Builtin => return Err(comptime_only("builtins")),
            TyKind::VariantCtor(..) => return Err(comptime_only("variant constructors")),
            TyKind::Range(_) => return Err(comptime_only("ranges")),
            TyKind::Opaque(_) => {
                self.dcx.emit(
                    Diag::error(format!(
                        "the size of `{}` is only known as the code runs",
                        self.ty_to_string(ty)
                    ))
                    .primary(span, "")
                    .note("it's a type a local holds, which isn't known while checking"),
                );
                return Err(ErrorReported);
            }
            TyKind::Infer(_) => unreachable!("inference variables are resolved before layout"),
            TyKind::Error => return Err(ErrorReported),
        })
    }

    /// The layout of a struct or enum, before `#[align(..)]`.
    fn adt_layout(
        &self,
        ty: Ty,
        inst: &crate::ty::Instance,
        span: Span,
    ) -> Result<Layout, ErrorReported> {
        Ok(match &*self.adt_fields(ty, span)? {
            AdtFields::Struct(fields) => self.struct_layout(fields, self.is_repr_c(inst.def))?,
            AdtFields::Enum(info) => {
                let repr_c = self.is_repr_c(inst.def);
                let explicit_repr =
                    matches!(&self.hir.def(inst.def).kind, DefKind::Enum(e) if e.repr.is_some());
                let variants = info
                    .variants
                    .iter()
                    .map(|v| self.struct_layout(&v.fields, repr_c))
                    .collect::<Result<Vec<_>, _>>()?;
                let direct = self.direct_enum_layout(info, &variants);
                // As C has it, or with the representation asked for, there's a tag.
                if repr_c || explicit_repr {
                    direct
                } else {
                    match self.niche_enum_layout(&variants) {
                        Some((niche, all_others_empty))
                            if all_others_empty || niche.size < direct.size =>
                        {
                            niche
                        }
                        _ => direct,
                    }
                }
            }
        })
    }

    /// Each field at the next offset aligned for it: in the order written if `in_order`,
    /// otherwise most-aligned first, which needs no padding between fields.
    fn struct_layout(&self, fields: &[FieldInfo], in_order: bool) -> Result<Layout, ErrorReported> {
        let layouts = fields
            .iter()
            .map(|field| self.layout_of(field.ty, field.span))
            .collect::<Result<Vec<_>, _>>()?;
        let mut order: Vec<usize> = (0..fields.len()).collect();
        if !in_order {
            // Stable, so equally aligned fields keep their order.
            order.sort_by_key(|&i| std::cmp::Reverse(layouts[i].align));
        }

        let mut offset = 0;
        let mut align = 1;
        let mut field_offsets = vec![0; fields.len()];
        for i in order {
            offset = align_up(offset, layouts[i].align);
            field_offsets[i] = offset;
            offset += layouts[i].size;
            align = align.max(layouts[i].align);
        }
        let niche = best_niche(
            layouts
                .iter()
                .zip(&field_offsets)
                .filter_map(|(layout, &at)| layout.niche.as_ref().map(|n| n.at(at))),
        );
        Ok(Layout {
            field_offsets,
            niche,
            ..Layout::new(align_up(offset, align), align)
        })
    }

    /// An enum as a tag holding the discriminant, followed by the variant's fields, placed
    /// as a struct's after the tag. The discriminants the tag never holds are its niche.
    fn direct_enum_layout(&self, info: &EnumInfo, variants: &[Layout]) -> Layout {
        let tag = self.int_layout(info.repr);
        let payload_size = variants.iter().map(|v| v.size).max().unwrap_or(0);
        let payload_align = variants.iter().map(|v| v.align).max().unwrap_or(1);
        let align = tag.align.max(payload_align);
        let payload_start = align_up(tag.size, payload_align);
        let size = if payload_size == 0 {
            tag.size
        } else {
            align_up(payload_start + payload_size, align)
        };
        // The discriminants run from the least to the greatest, as unsigned bytes.
        let niche = (tag.size <= 16 && !info.variants.is_empty()).then(|| {
            let modulus = BigInt::from(largest(tag.size)) + 1;
            let raw = |n: &BigInt| {
                let wrapped = ((n % &modulus) + &modulus) % &modulus;
                u128::try_from(wrapped).expect("wrapped to the tag's size")
            };
            let min = info
                .variants
                .iter()
                .map(|v| &v.discr)
                .min()
                .expect("there are variants");
            let max = info
                .variants
                .iter()
                .map(|v| &v.discr)
                .max()
                .expect("there are variants");
            Niche::new(0, tag.size, raw(min), raw(max))
        });
        Layout {
            variant_offsets: variants
                .iter()
                .map(|v| v.field_offsets.iter().map(|o| payload_start + o).collect())
                .collect(),
            niche,
            ..Layout::new(size, align)
        }
    }

    /// An enum with no tag, if it can have one: the largest variant is laid out as a struct,
    /// and the others are told by values its niche never holds, their fields fitting before
    /// or after the niche. Also whether the other variants hold nothing, which promises this
    /// layout (so `Option<&T>` is a pointer, `None` being null).
    fn niche_enum_layout(&self, variants: &[Layout]) -> Option<(Layout, bool)> {
        let dataful = (0..variants.len())
            .rev()
            .max_by_key(|&i| variants[i].size)?;
        let others = variants.len() as u128 - 1;
        let niche = variants[dataful].niche.clone()?;
        let (first, rest) = niche.reserve(others)?;
        let size = variants[dataful].size;
        let align = variants.iter().map(|v| v.align).max().unwrap_or(1);
        let mut variant_offsets = Vec::with_capacity(variants.len());
        for (i, v) in variants.iter().enumerate() {
            let shift = if i == dataful || v.size <= niche.offset {
                0
            } else {
                align_up(niche.offset + niche.size, v.align)
            };
            if shift + v.size > size {
                return None;
            }
            variant_offsets.push(v.field_offsets.iter().map(|o| shift + o).collect());
        }
        let all_others_empty = variants
            .iter()
            .enumerate()
            .all(|(i, v)| i == dataful || v.size == 0);
        let layout = Layout {
            variant_offsets,
            tag: TagEncoding::Niche {
                dataful: dataful as u32,
                niche,
                first,
            },
            niche: Some(rest),
            ..Layout::new(align_up(size, align), align)
        };
        Some((layout, all_others_empty))
    }
}
