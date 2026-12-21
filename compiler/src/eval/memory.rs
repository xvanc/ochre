//! Memory while compiling.
//!
//! Memory is a set of separate allocations, one per local whose address is taken, global,
//! temporary, or string literal. Each is an array of bytes laid out as at run time, so
//! pointer casts and byte-level views behave as they will on the target. A function a
//! function pointer points to has one too, with no bytes.
//!
//! A [`Pointer`] is not a number: it's an allocation plus an offset into it. That's what
//! lets the evaluator say *which* variable a bad access was meant for, and catch accesses
//! out of bounds, to variables that no longer exist, and to read-only memory. A pointer's
//! real address isn't known until link time, so it can't be turned into an integer. A
//! pointer made from an integer (`0xb8000 as *mut u8`) has no allocation: it can be stored
//! and passed around, but not dereferenced, as what's there only exists at run time.
//!
//! Alongside its bytes an allocation keeps:
//! - which bytes are initialized, so reading padding or an unset variable is an error
//!   rather than a garbage value;
//! - where pointers are stored in it (its *relocations*): a stored pointer's bytes hold its
//!   offset, and the relocation says which allocation it points into. When a global's value
//!   is emitted these become the linker's relocations.

use std::collections::{BTreeMap, HashMap};

use crate::{
    hir::DefId,
    index::{IndexVec, newtype_index},
    symbol::Symbol,
    ty::{Instance, Ty},
};

newtype_index!(pub struct AllocId = "alloc";);

/// An address while compiling: an allocation and an offset into it, or for a pointer made
/// from an integer, just the address.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub struct Pointer {
    pub alloc: Option<AllocId>,
    pub offset: u64,
}

impl Pointer {
    pub fn new(alloc: AllocId, offset: u64) -> Pointer {
        Pointer {
            alloc: Some(alloc),
            offset,
        }
    }

    pub fn offset_by(self, by: u64) -> Pointer {
        Pointer {
            offset: self.offset + by,
            ..self
        }
    }
}

/// What an allocation holds, for messages and for deciding what happens to it.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub enum AllocKind {
    /// A local variable whose address was taken, and the function it belongs to.
    Local { name: Symbol, func: DefId },
    /// A temporary, like the `5` in `&5`.
    Temp,
    /// A global's value. Read-only while compiling.
    Global(DefId),
    /// Memory a global's value points to, kept when the global's evaluation ended, to be
    /// emitted along with it. Read-only while compiling.
    Interned(DefId),
    /// A string literal's bytes.
    Str(Symbol),
    /// A byte string literal's bytes (as [`LiteralKind::ByteStr`](crate::ast::LiteralKind)
    /// holds them), or with `c_str`, a C string's, followed by a NUL.
    Bytes { bytes: Symbol, c_str: bool },
    /// A function, which a function pointer points to: the index of its instance (see
    /// [`Memory::fn_alloc`]). It has no bytes.
    Fn(u32),
    /// A type's vtable for a trait, which a pointer to a `dyn Trait` points to besides the
    /// value: the index of the pair (see [`Memory::vtable_alloc`]). It has no bytes: while
    /// compiling, what it holds is found from the type and the trait.
    Vtable(u32),
}

pub struct Allocation {
    bytes: Vec<u8>,
    init: Vec<bool>,
    /// Pointers stored here: at each offset, the allocation the pointer there points into.
    relocs: BTreeMap<u64, AllocId>,
    pub align: u64,
    pub mutable: bool,
    pub kind: AllocKind,
    /// Whether it still exists: a local's allocation is freed when its function returns.
    pub live: bool,
}

impl Allocation {
    pub fn size(&self) -> u64 {
        self.bytes.len() as u64
    }

    /// Its bytes as they'll be emitted: uninitialized ones, like padding, are zero.
    pub fn emitted_bytes(&self) -> Vec<u8> {
        self.bytes
            .iter()
            .zip(&self.init)
            .map(|(&b, &init)| if init { b } else { 0 })
            .collect()
    }

    /// The pointers stored in it: where each is, and the allocation it points into. The
    /// pointer's bytes hold its offset in that allocation.
    pub fn relocs(&self) -> impl Iterator<Item = (u64, AllocId)> + '_ {
        self.relocs.iter().map(|(&at, &target)| (at, target))
    }
}

/// Why an access failed.
#[derive(Clone, Copy, Debug)]
pub enum MemError {
    /// The pointer was made from an integer, so it has no memory behind it while compiling.
    NoAlloc(u64),
    /// The allocation was freed.
    Dead(AllocId),
    OutOfBounds {
        alloc: AllocId,
        offset: u64,
        size: u64,
    },
    Misaligned {
        alloc: AllocId,
        offset: u64,
        align: u64,
    },
    ReadOnly(AllocId),
    Uninit {
        alloc: AllocId,
        offset: u64,
    },
    /// Part of a stored pointer read as something other than a whole pointer.
    PointerBytes {
        alloc: AllocId,
        offset: u64,
    },
}

pub type MemResult<T = ()> = Result<T, MemError>;

pub struct Memory {
    allocs: IndexVec<AllocId, Allocation>,
    ptr_size: u64,
    /// Each global's allocation, made the first time its address is taken.
    pub globals: HashMap<DefId, AllocId>,
    strs: HashMap<Symbol, AllocId>,
    byte_strs: HashMap<AllocKind, AllocId>,
    /// The functions pointers point to, indexed by [`AllocKind::Fn`], and each one's
    /// allocation.
    fns: Vec<Instance>,
    fn_allocs: HashMap<Instance, AllocId>,
    /// The vtables pointers to `dyn` values point to, indexed by [`AllocKind::Vtable`]: the
    /// type and the trait. And each one's allocation.
    vtables: Vec<(Ty, Instance)>,
    vtable_allocs: HashMap<(Ty, Instance), AllocId>,
}

impl Memory {
    pub fn new(ptr_size: u64) -> Memory {
        Memory {
            allocs: IndexVec::default(),
            ptr_size,
            globals: HashMap::new(),
            strs: HashMap::new(),
            byte_strs: HashMap::new(),
            fns: vec![],
            fn_allocs: HashMap::new(),
            vtables: vec![],
            vtable_allocs: HashMap::new(),
        }
    }

    /// The allocation standing for `ty`'s vtable for the trait `tr`, shared by every
    /// pointer to a `dyn` of it.
    pub fn vtable_alloc(&mut self, ty: Ty, tr: &Instance) -> AllocId {
        let key = (ty, tr.clone());
        if let Some(&id) = self.vtable_allocs.get(&key) {
            return id;
        }
        let index = u32::try_from(self.vtables.len()).expect("fewer than 2^32 vtables");
        self.vtables.push(key.clone());
        let id = self.allocate(0, 1, false, AllocKind::Vtable(index));
        self.vtable_allocs.insert(key, id);
        id
    }

    /// The type and trait of the vtable `alloc` is, if it's one.
    pub fn vtable_at(&self, alloc: AllocId) -> Option<&(Ty, Instance)> {
        match self.allocs[alloc].kind {
            AllocKind::Vtable(index) => Some(&self.vtables[index as usize]),
            _ => None,
        }
    }

    /// The allocation a pointer to the function `inst` points to, shared by every such
    /// pointer. It has no bytes, so nothing can be read or written through it.
    pub fn fn_alloc(&mut self, inst: &Instance) -> AllocId {
        if let Some(&id) = self.fn_allocs.get(inst) {
            return id;
        }
        let index = u32::try_from(self.fns.len()).expect("fewer than 2^32 functions");
        self.fns.push(inst.clone());
        let id = self.allocate(0, 1, false, AllocKind::Fn(index));
        self.fn_allocs.insert(inst.clone(), id);
        id
    }

    /// The function `ptr` points to, if it's a pointer to one.
    pub fn fn_at(&self, ptr: Pointer) -> Option<&Instance> {
        match self.allocs[ptr.alloc?].kind {
            AllocKind::Fn(index) if ptr.offset == 0 => Some(&self.fns[index as usize]),
            _ => None,
        }
    }

    /// A new allocation of `size` uninitialized bytes.
    pub fn allocate(&mut self, size: u64, align: u64, mutable: bool, kind: AllocKind) -> AllocId {
        let size = usize::try_from(size).expect("sizes are checked by `layout_of`");
        self.allocs.push(Allocation {
            bytes: vec![0; size],
            init: vec![false; size],
            relocs: BTreeMap::new(),
            align,
            mutable,
            kind,
            live: true,
        })
    }

    pub fn get(&self, id: AllocId) -> &Allocation {
        &self.allocs[id]
    }

    pub fn get_mut(&mut self, id: AllocId) -> &mut Allocation {
        &mut self.allocs[id]
    }

    pub fn free(&mut self, id: AllocId) {
        self.allocs[id].live = false;
    }

    /// The read-only allocation holding a string literal's bytes, shared by every use.
    pub fn str_alloc(&mut self, s: Symbol) -> AllocId {
        if let Some(&id) = self.strs.get(&s) {
            return id;
        }
        let bytes = s.as_str().as_bytes();
        let id = self.allocate(bytes.len() as u64, 1, true, AllocKind::Str(s));
        self.write_bytes(Pointer::new(id, 0), bytes, 1)
            .expect("just allocated");
        self.allocs[id].mutable = false;
        self.strs.insert(s, id);
        id
    }

    /// The read-only allocation holding a byte or C string literal's bytes, shared by every
    /// use. See [`AllocKind::Bytes`].
    pub fn bytes_alloc(&mut self, bytes: Symbol, c_str: bool) -> AllocId {
        let kind = AllocKind::Bytes { bytes, c_str };
        if let Some(&id) = self.byte_strs.get(&kind) {
            return id;
        }
        let mut data = crate::ast::symbol_bytes(bytes);
        if c_str {
            data.push(0);
        }
        let id = self.allocate(data.len() as u64, 1, true, kind);
        self.write_bytes(Pointer::new(id, 0), &data, 1)
            .expect("just allocated");
        self.allocs[id].mutable = false;
        self.byte_strs.insert(kind, id);
        id
    }

    /// Checks that `size` bytes at `ptr` can be accessed with alignment `align`, and
    /// returns the allocation and the offset as an index.
    fn check(&self, ptr: Pointer, size: u64, align: u64) -> MemResult<(AllocId, usize)> {
        let Some(id) = ptr.alloc else {
            return Err(MemError::NoAlloc(ptr.offset));
        };
        let alloc = &self.allocs[id];
        if !alloc.live {
            return Err(MemError::Dead(id));
        }
        if ptr
            .offset
            .checked_add(size)
            .is_none_or(|end| end > alloc.size())
        {
            return Err(MemError::OutOfBounds {
                alloc: id,
                offset: ptr.offset,
                size,
            });
        }
        if alloc.align < align || !ptr.offset.is_multiple_of(align) {
            return Err(MemError::Misaligned {
                alloc: id,
                offset: ptr.offset,
                align,
            });
        }
        Ok((id, ptr.offset as usize))
    }

    fn check_mut(&self, ptr: Pointer, size: u64, align: u64) -> MemResult<(AllocId, usize)> {
        let (id, offset) = self.check(ptr, size, align)?;
        if !self.allocs[id].mutable {
            return Err(MemError::ReadOnly(id));
        }
        Ok((id, offset))
    }

    /// The stored pointers that overlap `start..start + len`, by where they start.
    fn overlapping_relocs(&self, id: AllocId, start: u64, len: u64) -> Vec<u64> {
        let from = start.saturating_sub(self.ptr_size - 1);
        self.allocs[id]
            .relocs
            .range(from..start + len)
            .map(|(&at, _)| at)
            .collect()
    }

    /// `size` bytes at `ptr`, which must be initialized and not part of a stored pointer.
    pub fn read_bytes(&self, ptr: Pointer, size: u64, align: u64) -> MemResult<&[u8]> {
        let (id, offset) = self.check(ptr, size, align)?;
        let alloc = &self.allocs[id];
        let range = offset..offset + size as usize;
        if let Some(i) = alloc.init[range.clone()].iter().position(|&init| !init) {
            return Err(MemError::Uninit {
                alloc: id,
                offset: (offset + i) as u64,
            });
        }
        if !self.overlapping_relocs(id, ptr.offset, size).is_empty() {
            return Err(MemError::PointerBytes {
                alloc: id,
                offset: ptr.offset,
            });
        }
        Ok(&alloc.bytes[range])
    }

    /// The pointer stored at `ptr`: one into an allocation if one was stored there, or one
    /// made from the integer there.
    pub fn read_ptr(&self, ptr: Pointer) -> MemResult<Pointer> {
        let size = self.ptr_size;
        let (id, offset) = self.check(ptr, size, size)?;
        let alloc = &self.allocs[id];
        let range = offset..offset + size as usize;
        if let Some(i) = alloc.init[range.clone()].iter().position(|&init| !init) {
            return Err(MemError::Uninit {
                alloc: id,
                offset: (offset + i) as u64,
            });
        }
        let mut word = [0; 8];
        word[..size as usize].copy_from_slice(&alloc.bytes[range]);
        let value = u64::from_le_bytes(word);
        match alloc.relocs.get(&ptr.offset) {
            Some(&target) => Ok(Pointer::new(target, value)),
            None if self.overlapping_relocs(id, ptr.offset, size).is_empty() => Ok(Pointer {
                alloc: None,
                offset: value,
            }),
            None => Err(MemError::PointerBytes {
                alloc: id,
                offset: ptr.offset,
            }),
        }
    }

    /// Removes the stored pointers overlapping `start..start + len`, so their bytes there
    /// can be overwritten. Their bytes outside that range are no longer meaningful.
    fn clear_relocs(&mut self, id: AllocId, start: u64, len: u64) {
        let ptr_size = self.ptr_size;
        for at in self.overlapping_relocs(id, start, len) {
            let alloc = &mut self.allocs[id];
            alloc.relocs.remove(&at);
            for i in at..at + ptr_size {
                if i < start || i >= start + len {
                    alloc.init[i as usize] = false;
                }
            }
        }
    }

    pub fn write_bytes(&mut self, ptr: Pointer, bytes: &[u8], align: u64) -> MemResult {
        let size = bytes.len() as u64;
        let (id, offset) = self.check_mut(ptr, size, align)?;
        self.clear_relocs(id, ptr.offset, size);
        let alloc = &mut self.allocs[id];
        alloc.bytes[offset..offset + bytes.len()].copy_from_slice(bytes);
        alloc.init[offset..offset + bytes.len()].fill(true);
        Ok(())
    }

    pub fn write_ptr(&mut self, ptr: Pointer, value: Pointer) -> MemResult {
        let size = self.ptr_size;
        let bytes = value.offset.to_le_bytes();
        self.write_bytes(ptr, &bytes[..size as usize], size)?;
        if let Some(target) = value.alloc {
            let id = ptr.alloc.expect("checked by `write_bytes`");
            self.allocs[id].relocs.insert(ptr.offset, target);
        }
        Ok(())
    }

    /// Copies `size` bytes from `src` to `dst`, as they are: which are initialized, and the
    /// pointers stored there. The two may overlap.
    pub fn copy(&mut self, src: Pointer, dst: Pointer, size: u64) -> MemResult {
        if size == 0 {
            return Ok(());
        }
        let (src_id, src_offset) = self.check(src, size, 1)?;
        let (dst_id, dst_offset) = self.check_mut(dst, size, 1)?;
        let from = &self.allocs[src_id];
        let range = src_offset..src_offset + size as usize;
        let bytes = from.bytes[range.clone()].to_vec();
        let init = from.init[range].to_vec();
        // A pointer stored only partly inside is copied as its bytes, which then mean
        // nothing: reading them as a pointer is an error.
        let relocs: Vec<(u64, AllocId)> = from
            .relocs
            .range(src.offset..src.offset + size)
            .filter(|&(&at, _)| at + self.ptr_size <= src.offset + size)
            .map(|(&at, &target)| (at - src.offset, target))
            .collect();
        self.clear_relocs(dst_id, dst.offset, size);
        let to = &mut self.allocs[dst_id];
        to.bytes[dst_offset..dst_offset + size as usize].copy_from_slice(&bytes);
        to.init[dst_offset..dst_offset + size as usize].copy_from_slice(&init);
        for (at, target) in relocs {
            to.relocs.insert(dst.offset + at, target);
        }
        Ok(())
    }

    /// Sets `size` bytes at `ptr` to `byte`.
    pub fn fill(&mut self, ptr: Pointer, byte: u8, size: u64) -> MemResult {
        if size == 0 {
            return Ok(());
        }
        self.write_bytes(ptr, &vec![byte; size as usize], 1)
    }

    /// Marks `size` bytes at `ptr` uninitialized: padding, when a whole value is written.
    pub fn write_uninit(&mut self, ptr: Pointer, size: u64) -> MemResult {
        let (id, offset) = self.check_mut(ptr, size, 1)?;
        self.clear_relocs(id, ptr.offset, size);
        self.allocs[id].init[offset..offset + size as usize].fill(false);
        Ok(())
    }

    /// Whether any of the `size` bytes at `ptr` is initialized: a value moved out leaves
    /// none.
    pub fn any_init(&self, ptr: Pointer, size: u64) -> bool {
        let Ok((id, offset)) = self.check(ptr, size, 1) else {
            return false;
        };
        self.allocs[id].init[offset..offset + size as usize]
            .iter()
            .any(|&init| init)
    }

    /// The allocations reachable from `roots` through stored pointers, `roots` included.
    pub fn reachable(&self, roots: impl IntoIterator<Item = AllocId>) -> Vec<AllocId> {
        let mut seen: Vec<AllocId> = vec![];
        let mut stack: Vec<AllocId> = roots.into_iter().collect();
        while let Some(id) = stack.pop() {
            if seen.contains(&id) {
                continue;
            }
            seen.push(id);
            stack.extend(self.allocs[id].relocs.values().copied());
        }
        seen
    }
}
