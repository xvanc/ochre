//! Typed indices: `IndexVec<DefId, Def>` can only be indexed by a `DefId`, so ids of different
//! kinds can't be mixed up.

use std::{
    fmt,
    marker::PhantomData,
    ops::{Index, IndexMut},
};

/// A newtype over `u32` used as an index. Implemented by `newtype_index!`.
pub trait Idx: Copy + Eq + std::hash::Hash + fmt::Debug {
    fn new(index: usize) -> Self;
    fn index(self) -> usize;
}

/// `newtype_index!(pub struct DefId = "d");` defines an index type that prints as `d0`, `d1`, ..
pub macro newtype_index($vis:vis struct $name:ident = $prefix:literal;) {
    #[derive(Clone, Copy, Eq, Hash, Ord, PartialEq, PartialOrd)]
    $vis struct $name(u32);

    impl $crate::index::Idx for $name {
        fn new(index: usize) -> Self {
            Self(u32::try_from(index).expect("index overflowed u32"))
        }

        fn index(self) -> usize {
            self.0 as usize
        }
    }

    impl ::std::fmt::Debug for $name {
        fn fmt(&self, f: &mut ::std::fmt::Formatter<'_>) -> ::std::fmt::Result {
            write!(f, "{}{}", $prefix, self.0)
        }
    }

    impl ::std::fmt::Display for $name {
        fn fmt(&self, f: &mut ::std::fmt::Formatter<'_>) -> ::std::fmt::Result {
            write!(f, "{}{}", $prefix, self.0)
        }
    }
}

/// A `Vec<T>` indexed by `I`.
pub struct IndexVec<I: Idx, T> {
    raw: Vec<T>,
    _marker: PhantomData<fn(&I)>,
}

impl<I: Idx, T> IndexVec<I, T> {
    pub const fn new() -> Self {
        Self {
            raw: Vec::new(),
            _marker: PhantomData,
        }
    }

    /// Appends `value`, returning its index.
    pub fn push(&mut self, value: T) -> I {
        let index = I::new(self.raw.len());
        self.raw.push(value);
        index
    }

    /// The index the next `push` will return.
    pub fn next_index(&self) -> I {
        I::new(self.raw.len())
    }

    pub fn len(&self) -> usize {
        self.raw.len()
    }

    pub fn iter(&self) -> std::slice::Iter<'_, T> {
        self.raw.iter()
    }

    pub fn iter_mut(&mut self) -> std::slice::IterMut<'_, T> {
        self.raw.iter_mut()
    }

    /// The elements, in order, as a plain `Vec`.
    pub fn into_raw(self) -> Vec<T> {
        self.raw
    }

    pub fn iter_enumerated(&self) -> impl Iterator<Item = (I, &T)> {
        self.raw.iter().enumerate().map(|(i, t)| (I::new(i), t))
    }

    pub fn indices(&self) -> impl Iterator<Item = I> + use<I, T> {
        (0..self.raw.len()).map(I::new)
    }
}

impl<I: Idx, T> Default for IndexVec<I, T> {
    fn default() -> Self {
        Self::new()
    }
}

impl<I: Idx, T> FromIterator<T> for IndexVec<I, T> {
    fn from_iter<It: IntoIterator<Item = T>>(iter: It) -> Self {
        Self {
            raw: iter.into_iter().collect(),
            _marker: PhantomData,
        }
    }
}

impl<I: Idx, T> Index<I> for IndexVec<I, T> {
    type Output = T;

    fn index(&self, index: I) -> &T {
        &self.raw[index.index()]
    }
}

impl<I: Idx, T> IndexMut<I> for IndexVec<I, T> {
    fn index_mut(&mut self, index: I) -> &mut T {
        &mut self.raw[index.index()]
    }
}

impl<I: Idx, T: fmt::Debug> fmt::Debug for IndexVec<I, T> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_map().entries(self.iter_enumerated()).finish()
    }
}
