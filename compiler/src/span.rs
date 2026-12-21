use std::ops::{Add, AddAssign, Deref};

#[derive(Clone, Copy, Debug, Hash, Eq, Ord, PartialEq, PartialOrd)]
pub struct BytePos(u32);

impl BytePos {
    pub const fn new(pos: u32) -> Self {
        Self(pos)
    }

    pub const fn as_usize(self) -> usize {
        self.0 as usize
    }
}

impl Add<u32> for BytePos {
    type Output = Self;
    fn add(self, rhs: u32) -> Self::Output {
        Self(self.0 + rhs)
    }
}

impl Add<usize> for BytePos {
    type Output = Self;
    fn add(self, rhs: usize) -> Self::Output {
        Self(self.0 + u32::try_from(rhs).unwrap())
    }
}

impl AddAssign<usize> for BytePos {
    fn add_assign(&mut self, rhs: usize) {
        *self = *self + rhs;
    }
}

#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub struct Span {
    start: BytePos,
    stop: BytePos,
}

impl Span {
    pub const DUMMY: Span = Span::new(BytePos(0), BytePos(0));

    pub const fn new(start: BytePos, stop: BytePos) -> Span {
        Self { start, stop }
    }

    pub const fn to(self, end: Span) -> Span {
        Self::new(self.start, end.stop)
    }

    /// The first byte.
    pub const fn lo(self) -> BytePos {
        self.start
    }

    /// One past the last byte.
    pub const fn hi(self) -> BytePos {
        self.stop
    }

    /// The empty span just after this one, as in "expected `;` here".
    pub const fn shrink_to_hi(self) -> Span {
        Self::new(self.stop, self.stop)
    }

    pub const fn is_dummy(self) -> bool {
        self.start.0 == 0 && self.stop.0 == 0
    }
}

#[derive(Clone, Copy, Debug)]
pub struct Spanned<T: ?Sized> {
    pub span: Span,
    pub value: T,
}

impl<T> Spanned<T> {
    pub const fn new(span: Span, value: T) -> Spanned<T> {
        Self { span, value }
    }
}

impl<T: ?Sized> Deref for Spanned<T> {
    type Target = T;

    fn deref(&self) -> &Self::Target {
        &self.value
    }
}
