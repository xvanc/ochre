use crate::{span::Span, symbol::Symbol};

#[derive(Clone, Debug)]
pub struct Literal {
    pub span: Span,
    pub kind: LiteralKind,
}

#[derive(Clone, Debug)]
pub enum LiteralKind {
    Bool(bool),
    Char(char),
    /// `b'a'`, a `u8`: the byte, as the `char` with its value.
    ByteChar(char),
    Str(Symbol),
    /// `b"hi"`, a `&[N]u8`: its bytes, each as the `char` with its value (see
    /// [`bytes_to_symbol`]), as they needn't be UTF-8.
    ByteStr(Symbol),
    /// `c"hi"`, a `*u8` to the bytes and a NUL after them: its bytes as for `ByteStr`,
    /// without the NUL. There's none inside.
    CStr(Symbol),
    Int(Symbol),
    /// The literal's text, as written: `1.5`, `0x1.8p3`.
    Float(Symbol),
}

/// Bytes as a symbol, each byte the `char` with its value, for byte and C strings.
pub fn bytes_to_symbol(bytes: &[u8]) -> Symbol {
    Symbol::new(&bytes.iter().map(|&b| char::from(b)).collect::<String>())
}

/// The bytes of a symbol made by [`bytes_to_symbol`].
pub fn symbol_bytes(s: Symbol) -> Vec<u8> {
    s.as_str()
        .chars()
        .map(|c| u8::try_from(c).expect("each char of a byte string is a byte"))
        .collect()
}

/// A byte or C string literal as source: `b"hi\n"`, `c"hi"`.
pub fn byte_str_to_string(bytes: Symbol, c_str: bool) -> String {
    let text = symbol_bytes(bytes).escape_ascii().to_string();
    format!("{}\"{text}\"", if c_str { "c" } else { "b" })
}

/// A byte literal as source: `b'a'`, `b'\xff'`.
pub fn byte_char_to_string(b: char) -> String {
    let b = u8::try_from(b).expect("a byte literal holds a byte");
    format!("b'{}'", b.escape_ascii())
}
