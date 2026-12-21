use std::{fmt, ops::Deref};

use crate::{span::Span, symbol::Symbol};

bitflags::bitflags! {
    #[derive(Clone, Copy, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
    pub struct TokenFlags : u8 {
        /// Starts a Line
        ///
        /// A line break comes between this token and the one before it (ignoring
        /// comments). The parser uses it to recover from a missing `;` at the end of a line.
        const NEWLINE_BEFORE = 1 << 0;
        /// Terminated Literal
        ///
        /// For [`String`](TokenKind::String) and [`Char`](TokenKind::Char) tokens,
        /// this flag is set if the closing [`Delim`](Delim) was present.
        const TERMINATED  = 1 << 1;
        /// Prefixed Literal
        ///
        /// For [`String`](TokenKind::String), [`Char`](TokenKind::Char), and
        /// [`Integer`](TokenKind::Integer) tokens, this flag is set if a prefix
        /// is present.
        const PREFIXED = 1 << 2;
    }
}

///  tokens, this flag is set if the closing [`Integer`](TokenKind::Integer)
///
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub struct Token {
    pub kind: TokenKind,
    pub span: Span,
    pub flags: TokenFlags,
}

#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub enum TokenKind {
    Backtick,
    At,
    Hash,
    Dollar,
    Question,

    OpenDelim(Delim),
    CloseDelim(Delim),

    Semi,
    Colon,
    Comma,
    Dot,
    /// `->`, raw pointer dereference
    RArrow,
    /// `=>`, between a match arm's pattern and its body
    FatArrow,
    /// `..`: a half-open range, or "the rest" in patterns
    DotDot,
    /// `..=`: an inclusive range
    DotDotEq,

    Equals,
    Tilde,
    Lt,
    Le,
    Gt,
    Ge,
    Eq,
    Ne,
    Exclm,
    LAnd,
    LOr,

    BinOp(BinOpToken),
    BinOpAssign(BinOpToken),

    Integer {
        base: u8,
        symbol: Symbol,
    },
    /// `1.5`, `1e10`, `0x1.8p3`: the literal's text, prefix and `_`s included.
    Float(Symbol),
    Ident(Symbol),
    /// A block or loop label, such as `'outer`. The symbol includes the leading `'`.
    Label(Symbol),

    String {
        prefix: Symbol,
        symbol: Symbol,
    },
    Char {
        prefix: Symbol,
        symbol: Symbol,
    },

    Comment,
    /// A `/*` comment that reaches the end of the file without its `*/`.
    UnterminatedComment,

    Eof,
}

impl Token {
    pub const EOF: Token = Self::new(TokenKind::Eof, Span::DUMMY);

    pub const fn new(kind: TokenKind, span: Span) -> Token {
        Self::with_flags(kind, span, TokenFlags::empty())
    }

    pub const fn with_flags(kind: TokenKind, span: Span, flags: TokenFlags) -> Token {
        Self { kind, span, flags }
    }
}

impl Deref for Token {
    type Target = TokenKind;

    #[inline(always)]
    fn deref(&self) -> &Self::Target {
        &self.kind
    }
}

impl TokenKind {
    pub fn ident(self) -> Option<Symbol> {
        match self {
            Self::Ident(ident) => Some(ident),
            _ => None,
        }
    }

    pub fn is_literal(self) -> bool {
        matches!(
            self,
            TokenKind::Integer { .. }
                | TokenKind::Float(_)
                | TokenKind::String { .. }
                | TokenKind::Char { .. }
        )
    }

    pub fn as_str(self) -> &'static str {
        match self {
            TokenKind::Backtick => "`",
            TokenKind::At => "@",
            TokenKind::Hash => "#",
            TokenKind::Dollar => "$",
            TokenKind::Question => "?",
            TokenKind::OpenDelim(delim) => delim.as_str(true),
            TokenKind::CloseDelim(delim) => delim.as_str(false),
            TokenKind::Semi => ";",
            TokenKind::Colon => ":",
            TokenKind::Comma => ",",
            TokenKind::Dot => ".",
            TokenKind::RArrow => "->",
            TokenKind::FatArrow => "=>",
            TokenKind::DotDot => "..",
            TokenKind::DotDotEq => "..=",
            TokenKind::Equals => "=",
            TokenKind::Tilde => "~",
            TokenKind::Lt => "<",
            TokenKind::Le => "<=",
            TokenKind::Gt => ">",
            TokenKind::Ge => ">=",
            TokenKind::Eq => "==",
            TokenKind::Ne => "!=",
            TokenKind::Exclm => "!",
            TokenKind::LAnd => "&&",
            TokenKind::LOr => "||",
            TokenKind::BinOp(tok) => tok.as_str(),
            TokenKind::BinOpAssign(tok) => tok.as_assign_str(),
            TokenKind::Integer { .. } => "integer",
            TokenKind::Float(_) => "float",
            TokenKind::Ident(_) => "identifier",
            TokenKind::Label(_) => "label",
            TokenKind::String { .. } => "string",
            TokenKind::Char { .. } => "char",
            TokenKind::Eof => "EOF",
            TokenKind::Comment => "comment",
            TokenKind::UnterminatedComment => "unterminated block comment",
        }
    }
}

impl fmt::Display for TokenKind {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(self.as_str())
    }
}

impl fmt::Display for Token {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        fmt::Display::fmt(&self.kind, f)
    }
}

#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub enum BinOpToken {
    Percent,
    Caret,
    And,
    Or,
    Star,
    Minus,
    Plus,
    Slash,
    Shl,
    Shr,
}

impl BinOpToken {
    pub const fn as_str(self) -> &'static str {
        match self {
            BinOpToken::Percent => "%",
            BinOpToken::Caret => "^",
            BinOpToken::And => "&",
            BinOpToken::Or => "|",
            BinOpToken::Star => "*",
            BinOpToken::Minus => "-",
            BinOpToken::Plus => "+",
            BinOpToken::Slash => "/",
            BinOpToken::Shl => "<<",
            BinOpToken::Shr => ">>",
        }
    }

    pub const fn as_assign_str(self) -> &'static str {
        match self {
            BinOpToken::Percent => "%=",
            BinOpToken::Caret => "^=",
            BinOpToken::And => "&=",
            BinOpToken::Or => "|=",
            BinOpToken::Star => "*=",
            BinOpToken::Minus => "-=",
            BinOpToken::Plus => "+=",
            BinOpToken::Slash => "/=",
            BinOpToken::Shl => "<<=",
            BinOpToken::Shr => ">>=",
        }
    }
}

#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub enum Delim {
    Paren,
    Brace,
    Bracket,
}

impl Delim {
    pub const fn as_str(self, open: bool) -> &'static str {
        if open {
            match self {
                Delim::Paren => "(",
                Delim::Brace => "{",
                Delim::Bracket => "[",
            }
        } else {
            match self {
                Delim::Paren => ")",
                Delim::Brace => "}",
                Delim::Bracket => "]",
            }
        }
    }
}

pub macro tok {
    (@) => (TokenKind::At),
    (#) => (TokenKind::Hash),
    ($) => (TokenKind::Dollar),
    (?) => (TokenKind::Question),
    ('(') => (TokenKind::OpenDelim(Delim::Paren)),
    ('{') => (TokenKind::OpenDelim(Delim::Brace)),
    ('[') => (TokenKind::OpenDelim(Delim::Bracket)),
    (')') => (TokenKind::CloseDelim(Delim::Paren)),
    ('}') => (TokenKind::CloseDelim(Delim::Brace)),
    (']') => (TokenKind::CloseDelim(Delim::Bracket)),
    (;) => (TokenKind::Semi),
    (:) => (TokenKind::Colon),
    (,) => (TokenKind::Comma),
    (.) => (TokenKind::Dot),
    (->) => (TokenKind::RArrow),
    (=>) => (TokenKind::FatArrow),
    (..) => (TokenKind::DotDot),
    (..=) => (TokenKind::DotDotEq),
    (=) => (TokenKind::Equals),
    (~) => (TokenKind::Tilde),
    (<) => (TokenKind::Lt),
    (<=) => (TokenKind::Le),
    (>) => (TokenKind::Gt),
    (>=) => (TokenKind::Ge),
    (==) => (TokenKind::Eq),
    (!=) => (TokenKind::Ne),
    (!) => (TokenKind::Exclm),
    (&&) => (TokenKind::LAnd),
    (||) => (TokenKind::LOr),
    (%) => (TokenKind::BinOp(BinOpToken::Percent)),
    (^) => (TokenKind::BinOp(BinOpToken::Caret)),
    (&) => (TokenKind::BinOp(BinOpToken::And)),
    (|) => (TokenKind::BinOp(BinOpToken::Or)),
    (*) => (TokenKind::BinOp(BinOpToken::Star)),
    (-) => (TokenKind::BinOp(BinOpToken::Minus)),
    (+) => (TokenKind::BinOp(BinOpToken::Plus)),
    (/) => (TokenKind::BinOp(BinOpToken::Slash)),
    (<<) => (TokenKind::BinOp(BinOpToken::Shl)),
    (>>) => (TokenKind::BinOp(BinOpToken::Shr)),
    (%=) => (TokenKind::BinOpAssign(BinOpToken::Percent)),
    (^=) => (TokenKind::BinOpAssign(BinOpToken::Caret)),
    (&=) => (TokenKind::BinOpAssign(BinOpToken::And)),
    (|=) => (TokenKind::BinOpAssign(BinOpToken::Or)),
    (*=) => (TokenKind::BinOpAssign(BinOpToken::Star)),
    (-=) => (TokenKind::BinOpAssign(BinOpToken::Minus)),
    (+=) => (TokenKind::BinOpAssign(BinOpToken::Plus)),
    (/=) => (TokenKind::BinOpAssign(BinOpToken::Slash)),
    (<<=) => (TokenKind::BinOpAssign(BinOpToken::Shl)),
    (>>=) => (TokenKind::BinOpAssign(BinOpToken::Shr)),
    (EOF) => (TokenKind::Eof),
}
