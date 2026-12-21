use std::{
    collections::HashMap,
    fmt,
    sync::{LazyLock, RwLock},
};

macro_rules! symbols {
    (
        keywords { $($kw:ident: $kw_str:literal),* $(,)? }
        symbols { $($sym:ident $(: $sym_str:literal)?),* $(,)? }
    ) => {
        // Counted in two enums, so the markers at their ends take no index of their own:
        // symbols are numbered on from the last keyword.
        #[repr(u32)]
        #[allow(non_camel_case_types, dead_code)]
        enum KwIndex {
            $($kw,)*
            __KW_MAX
        }

        #[repr(u32)]
        #[allow(non_camel_case_types, dead_code)]
        enum SymIndex {
            $($sym,)*
            __SYM_MAX
        }

        #[allow(non_upper_case_globals, dead_code)]
        pub mod kw {
            use super::{Symbol, KwIndex};
            $(pub const $kw: Symbol = Symbol(KwIndex::$kw as u32);)*
            /// One past the last keyword.
            pub const MAX: Symbol = Symbol(KwIndex::__KW_MAX as u32);
        }

        #[allow(non_upper_case_globals, dead_code)]
        pub mod sym {
            use super::{Symbol, KwIndex, SymIndex};
            $(pub const $sym: Symbol = Symbol(KwIndex::__KW_MAX as u32 + SymIndex::$sym as u32);)*
            /// One past the last symbol.
            pub const MAX: Symbol = Symbol(KwIndex::__KW_MAX as u32 + SymIndex::__SYM_MAX as u32);
        }

        impl Interner {
            fn prefilled() -> Self {
                const PREFILL: &[&str] = &[
                    $($kw_str),*,
                    $(symbols!(
                        str $sym $(, $sym_str)?
                    )),*
                ];
                Self {
                    key_to_str: PREFILL.into(),
                    str_to_key: PREFILL.iter().copied().zip(0..).collect(),
                }
            }
        }
    };
    (str $sym:ident, $sym_str:literal) => {
        $sym_str
    };
    (str $sym:ident) => {
        stringify!($sym)
    };
}

symbols! {
    keywords {
        Empty:      "",

        Function:   "function",

        Const:      "const",
        Mut:        "mut",
        Break:      "break",
        Fn:         "fn",
        Let:        "let",
        Static:     "static",
        If:         "if",
        Else:       "else",
        While:      "while",
        Loop:       "loop",
        Continue:   "continue",
        Return:     "return",
        Defer:      "defer",
        As:         "as",
        True:       "true",
        False:      "false",
        Struct:     "struct",
        Trait:      "trait",
        Impl:       "impl",
        For:        "for",
        Dyn:        "dyn",
        Enum:       "enum",
        Match:      "match",
        Is:         "is",
        Underscore: "_",
        Where:      "where",
        In:         "in",
        Extern:     "extern",
        Mod:        "mod",
        Use:        "use",
        Pub:        "pub",
    }

    symbols {
        SelfTy:     "Self",
        SelfValue:  "self",
        // `@root` and `@super` as segments of a `use` path.
        AtRoot:     "@root",
        AtSuper:    "@super",
        c,
        b,
        Break,
        Continue,
        branch,
        val,
        residual,
        from_residual,
        is_constant,
        is_comptime,
    }
}

/// The strings of every symbol. It lives as long as the program, so each string it's
/// given is leaked to make a `&'static str` of it.
struct Interner {
    key_to_str: Vec<&'static str>,
    str_to_key: HashMap<&'static str, u32>,
}

impl Interner {
    fn intern(&mut self, s: &str) -> Symbol {
        if let Some(key) = self.str_to_key.get(s) {
            return Symbol(*key);
        }

        let s: &'static str = Box::leak(s.into());
        let key = u32::try_from(self.key_to_str.len()).unwrap();
        self.key_to_str.push(s);
        self.str_to_key.insert(s, key);

        Symbol(key)
    }
}

static SYMBOL_INTERNER: LazyLock<RwLock<Interner>> =
    LazyLock::new(|| RwLock::new(Interner::prefilled()));

#[derive(Clone, Copy, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub struct Symbol(u32);

impl Symbol {
    pub fn new(s: &str) -> Symbol {
        let mut interner = SYMBOL_INTERNER.write().unwrap();
        interner.intern(s)
    }

    pub fn is_keyword(self) -> bool {
        self < kw::MAX
    }

    pub fn as_str(self) -> &'static str {
        SYMBOL_INTERNER.read().unwrap().key_to_str[self.0 as usize]
    }
}

impl fmt::Debug for Symbol {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "Symbol({}, {})", self.0, self.as_str())
    }
}

impl fmt::Display for Symbol {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(self.as_str())
    }
}
