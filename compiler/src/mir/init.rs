//! Checks that every variable has a value where it's used, that nothing is used after it's
//! been moved, and that a variable without `mut` is given a value only once.
//!
//! The type checker can't see this: `let x: u8;` may be given its value later, on each path
//! through an `if`, and a value moved on one path is still there on another. So this follows
//! the paths in the MIR. It tracks *move paths*: each variable, and each part of one (a
//! field, or the fields of an enum's variant) that's moved or assigned on its own. For each
//! point in the body it works out, joining what reaches a block along each of its edges,
//! which paths
//!
//! - may have a value, and which may not;
//! - may have been moved out of (for the message: "used after move" rather than "not
//!   initialized"); and
//! - have ever had a value since their storage started (for assigning twice).
//!
//! Then:
//!
//! - using a path that may not have a value, or any part of it, is an error;
//! - moving out through a reference, pointer, or index is an error, as it would leave
//!   something another owner sees without a value; so is moving a field out of a value
//!   whose type has its own `Drop`, which needs all of it;
//! - assigning a variable without `mut` that may have had a value is an error; and
//! - assigning part of a variable needs the rest of it to have a value.
//!
//! A path has no value when its storage starts or ends, or after it's moved out of; it gets
//! one, with all its parts, when it's assigned. Assigning a field that was moved out of gives
//! the whole its value back.

use std::collections::{HashMap, HashSet, VecDeque};

use crate::{
    ast::Mutability,
    diagnostics::{Diag, ErrorReported},
    hir::DefId,
    index::{Idx, IndexVec},
    mir::{
        BlockId, Body, Local, Operand, Place, Proj, Rvalue, START_BLOCK, StatementKind,
        TerminatorKind,
    },
    span::Span,
    tcx::{AdtFields, TyCtxt},
    ty::{Ty, TyKind},
};

/// Checks `body`, reporting each variable's first mistake.
pub fn check(tcx: &TyCtxt<'_>, body: &Body) -> Result<(), ErrorReported> {
    let analysis = analyze(tcx, body);

    // Now that the states are known, go over each block once more to report.
    let mut checker = Checker::new(tcx, body, &analysis.paths, true);
    for (block, state) in analysis.entry.iter_enumerated() {
        if let Some(state) = state {
            checker.block(block, &mut state.clone());
        }
    }
    if checker.failed {
        Err(ErrorReported)
    } else {
        Ok(())
    }
}

/// What's known of each move path at the start of each block.
pub(super) struct Analysis {
    pub(super) paths: MovePaths,
    /// `None` for a block nothing reaches.
    pub(super) entry: IndexVec<BlockId, Option<State>>,
}

impl Analysis {
    /// What's known just before `block`'s terminator, if anything reaches it.
    pub(super) fn before_terminator(
        &self,
        tcx: &TyCtxt<'_>,
        body: &Body,
        block: BlockId,
    ) -> Option<State> {
        let mut state = self.entry[block].clone()?;
        Checker::new(tcx, body, &self.paths, false).statements(block, &mut state);
        Some(state)
    }
}

/// Works out what's known of each move path at the start of each block of `body`.
pub(super) fn analyze(tcx: &TyCtxt<'_>, body: &Body) -> Analysis {
    let paths = MovePaths::new(body);
    let mut start = State::new(paths.paths.len());
    for arg in 1..=body.arg_count {
        start.init(&paths, paths.root(Local::new(arg)));
    }

    // What holds on entry to each block: `None` for those not reached yet.
    let mut entry: IndexVec<BlockId, Option<State>> = body.blocks.iter().map(|_| None).collect();
    entry[START_BLOCK] = Some(start);
    let mut quiet = Checker::new(tcx, body, &paths, false);
    let mut queue = VecDeque::from([START_BLOCK]);
    while let Some(block) = queue.pop_front() {
        let mut state = entry[block]
            .clone()
            .expect("only reached blocks are queued");
        quiet.block(block, &mut state);
        for succ in body.blocks[block].terminator.kind.successors() {
            let changed = match &mut entry[succ] {
                Some(e) => e.join(&state),
                slot @ None => {
                    *slot = Some(state.clone());
                    true
                }
            };
            if changed && !queue.contains(&succ) {
                queue.push_back(succ);
            }
        }
    }
    Analysis { paths, entry }
}

/// The locals that hold a pointer to a global, made for each use of one: what's behind them
/// is the global, by its name.
fn globals(body: &Body) -> HashMap<Local, DefId> {
    let mut found = HashMap::new();
    for stmt in body.blocks.iter().flat_map(|b| &b.stmts) {
        if let StatementKind::Assign(place, rvalue) = &stmt.kind
            && let Rvalue::Global(def) = **rvalue
            && place.projection.is_empty()
        {
            found.insert(place.local, def);
        }
    }
    found
}

// ---------------------------------------------------------------------------------------------
// Move paths
// ---------------------------------------------------------------------------------------------

pub(super) type PathId = usize;

/// A local, or a part of one reached through fields and variants (not through a reference,
/// pointer, or index, which lead to memory the local doesn't own).
pub(super) struct MovePath {
    pub(super) local: Local,
    pub(super) projection: Vec<Proj>,
    pub(super) parent: Option<PathId>,
    pub(super) children: Vec<PathId>,
}

pub(super) struct MovePaths {
    pub(super) paths: Vec<MovePath>,
    lookup: HashMap<(Local, Vec<Proj>), PathId>,
}

impl MovePaths {
    /// A path for each local, and for each part of one the body uses.
    fn new(body: &Body) -> MovePaths {
        let mut paths = MovePaths {
            paths: vec![],
            lookup: HashMap::new(),
        };
        for local in body.locals.indices() {
            paths.add(local, &[]);
        }
        let mut add_place = |place: &Place| {
            let own = place
                .projection
                .iter()
                .position(|p| matches!(p, Proj::Deref | Proj::Index(_)))
                .unwrap_or(place.projection.len());
            paths.add(place.local, &place.projection[..own]);
        };
        for block in body.blocks.iter() {
            for stmt in &block.stmts {
                match &stmt.kind {
                    StatementKind::Assign(place, rvalue) => {
                        add_place(place);
                        for_each_place_in_rvalue(rvalue, &mut add_place);
                    }
                    StatementKind::Snapshot(_, Operand::Copy(place) | Operand::Move(place)) => {
                        add_place(place)
                    }
                    _ => {}
                }
            }
            for_each_place_in_terminator(&block.terminator.kind, &mut add_place);
        }
        paths
    }

    /// The path of `local` with `projection`, made with its parents if need be.
    fn add(&mut self, local: Local, projection: &[Proj]) -> PathId {
        if let Some(&id) = self.lookup.get(&(local, projection.to_vec())) {
            return id;
        }
        let parent = projection
            .split_last()
            .map(|(_, rest)| self.add(local, rest));
        let id = self.paths.len();
        self.paths.push(MovePath {
            local,
            projection: projection.to_vec(),
            parent,
            children: vec![],
        });
        if let Some(parent) = parent {
            self.paths[parent].children.push(id);
        }
        self.lookup.insert((local, projection.to_vec()), id);
        id
    }

    pub(super) fn root(&self, local: Local) -> PathId {
        self.lookup[&(local, vec![])]
    }

    /// The part of `path` that `proj` reaches, if it has a path of its own.
    pub(super) fn child(&self, path: PathId, proj: &Proj) -> Option<PathId> {
        let data = &self.paths[path];
        let mut projection = data.projection.clone();
        projection.push(proj.clone());
        self.lookup.get(&(data.local, projection)).copied()
    }

    /// The path `place` is in, and whether it goes on through a reference, pointer, or
    /// index into memory the path doesn't own.
    pub(super) fn find(&self, place: &Place) -> (PathId, bool) {
        let own = place
            .projection
            .iter()
            .position(|p| matches!(p, Proj::Deref | Proj::Index(_)));
        let len = own.unwrap_or(place.projection.len());
        (
            self.lookup[&(place.local, place.projection[..len].to_vec())],
            own.is_some(),
        )
    }

    /// `path` and every part of it.
    pub(super) fn subtree(&self, path: PathId) -> Vec<PathId> {
        let mut found = vec![path];
        let mut i = 0;
        while i < found.len() {
            found.extend(&self.paths[found[i]].children);
            i += 1;
        }
        found
    }

    /// The paths `path` is a part of, innermost first.
    fn ancestors(&self, path: PathId) -> Vec<PathId> {
        let mut found = vec![];
        let mut cur = self.paths[path].parent;
        while let Some(p) = cur {
            found.push(p);
            cur = self.paths[p].parent;
        }
        found
    }

    /// Whether `a` and `b` overlap: one is a part of the other.
    fn related(&self, a: PathId, b: PathId) -> bool {
        a == b || self.ancestors(a).contains(&b) || self.ancestors(b).contains(&a)
    }

    pub(super) fn place(&self, path: PathId) -> Place {
        Place {
            local: self.paths[path].local,
            projection: self.paths[path].projection.clone(),
        }
    }
}

fn for_each_place_in_operand(op: &Operand, f: &mut impl FnMut(&Place)) {
    if let Operand::Copy(place) | Operand::Move(place) = op {
        f(place);
    }
}

fn for_each_place_in_rvalue(rvalue: &Rvalue, f: &mut impl FnMut(&Place)) {
    match rvalue {
        Rvalue::Use(op)
        | Rvalue::UnaryOp(_, op)
        | Rvalue::Cast(_, op, _)
        | Rvalue::Repeat(op, _) => for_each_place_in_operand(op, f),
        Rvalue::BinaryOp(_, a, b) | Rvalue::CheckedBinaryOp(_, a, b) => {
            for_each_place_in_operand(a, f);
            for_each_place_in_operand(b, f);
        }
        Rvalue::Aggregate(_, ops) | Rvalue::Build(_, ops) => {
            ops.iter().for_each(|op| for_each_place_in_operand(op, f))
        }
        Rvalue::Ref(_, place) | Rvalue::Discriminant(place) | Rvalue::Len(place) => f(place),
        Rvalue::Global(_) => {}
    }
}

fn for_each_place_in_terminator(kind: &TerminatorKind, f: &mut impl FnMut(&Place)) {
    match kind {
        TerminatorKind::Goto(_) | TerminatorKind::Return | TerminatorKind::Unreachable => {}
        TerminatorKind::SwitchInt { discr, .. } => for_each_place_in_operand(discr, f),
        TerminatorKind::Call {
            func, args, dest, ..
        } => {
            for_each_place_in_operand(func, f);
            args.iter().for_each(|op| for_each_place_in_operand(op, f));
            f(dest);
        }
        TerminatorKind::Assert { cond, msg, .. } => {
            for_each_place_in_operand(cond, f);
            msg.operands()
                .into_iter()
                .for_each(|op| for_each_place_in_operand(op, f));
        }
        TerminatorKind::Drop { place, .. } => f(place),
    }
}

// ---------------------------------------------------------------------------------------------
// The state at a point
// ---------------------------------------------------------------------------------------------

/// What's known of each move path at a point, joined over the paths that reach it.
#[derive(Clone)]
pub(super) struct State {
    pub(super) maybe_init: Vec<bool>,
    pub(super) maybe_uninit: Vec<bool>,
    maybe_moved: Vec<bool>,
    ever_init: Vec<bool>,
}

/// Why a path is left without a value.
#[derive(Clone, Copy, PartialEq)]
enum Gone {
    /// Its storage started or ended.
    Storage,
    Moved,
    /// It was dropped, as before it's assigned over: it still counts as having had a
    /// value, for assigning a variable without `mut` twice.
    Dropped,
}

impl State {
    fn new(n: usize) -> State {
        State {
            maybe_init: vec![false; n],
            maybe_uninit: vec![true; n],
            maybe_moved: vec![false; n],
            ever_init: vec![false; n],
        }
    }

    /// `path`, and all of it, is given a value.
    fn init(&mut self, paths: &MovePaths, path: PathId) {
        for p in paths.subtree(path) {
            self.maybe_init[p] = true;
            self.maybe_uninit[p] = false;
            self.maybe_moved[p] = false;
            self.ever_init[p] = true;
        }
    }

    /// `path`, and all of it, is left without a value.
    fn uninit(&mut self, paths: &MovePaths, path: PathId, why: Gone) {
        for p in paths.subtree(path) {
            self.maybe_init[p] = false;
            self.maybe_uninit[p] = true;
            self.maybe_moved[p] = why == Gone::Moved;
            if why == Gone::Storage {
                self.ever_init[p] = false;
            }
        }
    }

    /// Adds what holds along another edge into the same block. Whether that changed it.
    fn join(&mut self, other: &State) -> bool {
        let mut changed = false;
        for (mine, theirs) in [
            (&mut self.maybe_init, &other.maybe_init),
            (&mut self.maybe_uninit, &other.maybe_uninit),
            (&mut self.maybe_moved, &other.maybe_moved),
            (&mut self.ever_init, &other.ever_init),
        ] {
            for (a, &b) in mine.iter_mut().zip(theirs) {
                if b && !*a {
                    *a = true;
                    changed = true;
                }
            }
        }
        changed
    }
}

// ---------------------------------------------------------------------------------------------
// Checking
// ---------------------------------------------------------------------------------------------

/// How a place is used, for the messages.
#[derive(Clone, Copy, PartialEq)]
enum Use {
    Read,
    Borrow,
}

struct Checker<'a, 'tcx> {
    tcx: &'a TyCtxt<'tcx>,
    body: &'a Body,
    paths: &'a MovePaths,
    globals: HashMap<Local, DefId>,
    /// Whether to report mistakes, which is only done once the states are known.
    report: bool,
    /// The variables a mistake has been reported for, so each is reported once.
    reported: HashSet<Local>,
    /// Where a bad move has been reported, as a statement may be lowered more than once.
    reported_spans: HashSet<Span>,
    failed: bool,
}

impl<'a, 'tcx> Checker<'a, 'tcx> {
    fn new(tcx: &'a TyCtxt<'tcx>, body: &'a Body, paths: &'a MovePaths, report: bool) -> Self {
        Checker {
            tcx,
            body,
            paths,
            globals: globals(body),
            report,
            reported: HashSet::new(),
            reported_spans: HashSet::new(),
            failed: false,
        }
    }

    /// Goes through `block`, from `state` at its start to what holds at its end.
    fn block(&mut self, block: BlockId, state: &mut State) {
        self.statements(block, state);
        self.terminator(block, state);
    }

    fn statements(&mut self, block: BlockId, state: &mut State) {
        for stmt in &self.body.blocks[block].stmts {
            match &stmt.kind {
                StatementKind::Assign(place, rvalue) => {
                    self.rvalue(state, rvalue, stmt.span);
                    self.write(state, place, stmt.span);
                }
                StatementKind::StorageLive(local) | StatementKind::StorageDead(local) => {
                    state.uninit(self.paths, self.paths.root(*local), Gone::Storage);
                }
                StatementKind::Snapshot(_, op) => self.operand(state, op, stmt.span),
            }
        }
    }

    fn terminator(&mut self, block: BlockId, state: &mut State) {
        let data = &self.body.blocks[block];
        let span = data.terminator.span;
        match &data.terminator.kind {
            // Whether there's a value to drop is for drop elaboration to work out.
            TerminatorKind::Drop { place, .. } => {
                let (path, indirect) = self.paths.find(place);
                if !indirect {
                    state.uninit(self.paths, path, Gone::Dropped);
                }
            }
            TerminatorKind::Goto(_) | TerminatorKind::Return | TerminatorKind::Unreachable => {}
            TerminatorKind::SwitchInt { discr, .. } => self.operand(state, discr, span),
            TerminatorKind::Call {
                func, args, dest, ..
            } => {
                self.operand(state, func, span);
                for arg in args {
                    self.operand(state, arg, span);
                }
                self.write(state, dest, span);
            }
            TerminatorKind::Assert { cond, msg, .. } => {
                self.operand(state, cond, span);
                for op in msg.operands() {
                    self.operand(state, op, span);
                }
            }
        }
    }

    fn rvalue(&mut self, state: &mut State, rvalue: &Rvalue, span: Span) {
        match rvalue {
            Rvalue::Use(op)
            | Rvalue::UnaryOp(_, op)
            | Rvalue::Cast(_, op, _)
            | Rvalue::Repeat(op, _) => self.operand(state, op, span),
            Rvalue::BinaryOp(_, a, b) | Rvalue::CheckedBinaryOp(_, a, b) => {
                self.operand(state, a, span);
                self.operand(state, b, span);
            }
            Rvalue::Aggregate(_, ops) | Rvalue::Build(_, ops) => {
                for op in ops {
                    self.operand(state, op, span);
                }
            }
            Rvalue::Ref(_, place) => self.read(state, place, span, Use::Borrow),
            Rvalue::Discriminant(place) | Rvalue::Len(place) => {
                self.read(state, place, span, Use::Read)
            }
            Rvalue::Global(_) => {}
        }
    }

    fn operand(&mut self, state: &mut State, op: &Operand, span: Span) {
        match op {
            Operand::Copy(place) => self.read(state, place, span, Use::Read),
            Operand::Move(place) => {
                self.read(state, place, span, Use::Read);
                let (path, indirect) = self.paths.find(place);
                if indirect {
                    self.move_out_of_borrowed(place, span);
                } else {
                    self.move_out_of_drop(path, place, span);
                    state.uninit(self.paths, path, Gone::Moved);
                }
            }
            Operand::Const(_) => {}
        }
    }

    /// Reading `place` needs all of its path to have a value (or, through a reference or
    /// pointer, the path holding it), and each index used in it.
    fn read(&mut self, state: &State, place: &Place, span: Span, how: Use) {
        self.indices(state, place, span);
        let (path, _) = self.paths.find(place);
        self.use_path(state, path, span, how);
    }

    /// Assigning `place`: all of a path gives it a value; part of one needs the rest to
    /// have one; and through a reference or pointer, reads the path that holds it.
    fn write(&mut self, state: &mut State, place: &Place, span: Span) {
        self.indices(state, place, span);
        let (path, indirect) = self.paths.find(place);
        if indirect {
            self.use_path(state, path, span, Use::Read);
            return;
        }
        let ancestors = self.paths.ancestors(path);
        match ancestors.last() {
            None => {
                if state.ever_init[path] {
                    self.assigned_twice(place.local, span);
                }
            }
            Some(_) => {
                if let Some(&whole) = ancestors.iter().rev().find(|&&a| state.maybe_uninit[a]) {
                    self.partly_assigned(state, whole, span);
                }
            }
        }
        state.init(self.paths, path);
    }

    fn indices(&mut self, state: &State, place: &Place, span: Span) {
        for proj in &place.projection {
            if let Proj::Index(index) = *proj {
                self.use_path(state, self.paths.root(index), span, Use::Read);
            }
        }
    }

    /// Using `path` needs all of it to have a value.
    fn use_path(&mut self, state: &State, path: PathId, span: Span, how: Use) {
        let subtree = self.paths.subtree(path);
        let Some(&missing) = subtree.iter().find(|&&p| state.maybe_uninit[p]) else {
            return;
        };
        let local = self.paths.paths[path].local;
        let Some((name, decl_span)) = self.first_mistake(local) else {
            return;
        };
        let moved: Vec<PathId> = subtree
            .iter()
            .copied()
            .filter(|&p| state.maybe_moved[p])
            .collect();
        // Moved as a whole (or as part of something bigger) rather than in parts.
        let whole = state.maybe_moved[path];
        if moved.is_empty() {
            let (what, label) = if state.maybe_init[missing] {
                ("is possibly-uninitialized", "it is possibly-uninitialized")
            } else {
                ("isn't initialized", "it isn't initialized")
            };
            self.emit(
                Diag::error(format!("used binding `{name}` {what}"))
                    .code("E0381")
                    .primary(span, format!("`{name}` used here but {label}"))
                    .secondary(decl_span, "binding declared here but left uninitialized"),
            );
            return;
        }
        // What was moved: the outermost path moved as a whole that holds `path`, or else
        // the first part of `path` that was moved out.
        let moved_path = if whole {
            let ancestors = self.paths.ancestors(path);
            ancestors
                .into_iter()
                .rev()
                .find(|&a| state.maybe_moved[a])
                .unwrap_or(path)
        } else {
            moved[0]
        };
        let described = self.describe(if whole { moved_path } else { path });
        let verb = if how == Use::Borrow { "borrow" } else { "use" };
        let partly = if whole { "" } else { "partially " };
        let label = if how == Use::Borrow {
            "value borrowed here after move"
        } else {
            "value used here after move"
        };
        let mut diag = Diag::error(format!("{verb} of {partly}moved value: `{described}`"))
            .code("E0382")
            .primary(span, label);
        match self.move_site(moved_path, span) {
            Some(at) if at == span => {
                diag = diag.secondary(
                    at,
                    "value moved here, in the previous iteration of the loop",
                );
            }
            Some(at) => diag = diag.secondary(at, "value moved here"),
            None => {}
        }
        let ty = self
            .paths
            .place(moved_path)
            .ty(self.tcx, &self.body.locals)
            .ty;
        diag = diag.note(format!(
            "move occurs because `{}` has type `{}`, which doesn't implement `Copy`",
            self.describe(moved_path),
            self.tcx.ty_to_string(ty)
        ));
        self.emit(diag);
    }

    fn partly_assigned(&mut self, state: &State, whole: PathId, span: Span) {
        let local = self.paths.paths[whole].local;
        let Some((name, decl_span)) = self.first_mistake(local) else {
            return;
        };
        if state.maybe_moved[whole] {
            let described = self.describe(whole);
            let mut diag = Diag::error(format!("assign to part of moved value: `{described}`"))
                .code("E0382")
                .primary(span, "value partially assigned here after move");
            if let Some(at) = self.move_site(whole, span) {
                diag = diag.secondary(at, "value moved here");
            }
            self.emit(diag);
            return;
        }
        self.emit(
            Diag::error(format!(
                "partially assigned binding `{name}` isn't fully initialized"
            ))
            .code("E0381")
            .primary(
                span,
                format!("`{name}` partially assigned here but it isn't fully initialized"),
            )
            .secondary(decl_span, "binding declared here but left uninitialized")
            .note("a part of a variable can be assigned only once all of it has a value"),
        );
    }

    fn assigned_twice(&mut self, local: Local, span: Span) {
        let decl = &self.body.locals[local];
        if decl.var.is_some_and(|v| v.mutable) {
            return;
        }
        let Some((name, _)) = self.first_mistake(local) else {
            return;
        };
        let diag = Diag::error(format!(
            "cannot assign twice to immutable variable `{name}`"
        ))
        .code("E0384")
        .primary(span, "cannot assign twice to immutable variable");
        let diag = match self.other_assignment(local, span) {
            Some(first) => diag.secondary(first, format!("first assignment to `{name}`")),
            None => diag.note("this assignment can run more than once, as in a loop"),
        };
        self.emit(diag.help(format!(
            "consider making this binding mutable: `mut {name}`"
        )));
    }

    /// Moving out of `place`, which is behind a reference, pointer, or index.
    fn move_out_of_borrowed(&mut self, place: &Place, span: Span) {
        if !self.report || !self.reported_spans.insert(span) {
            return;
        }
        let tcx = self.tcx;
        let ty = place.ty(tcx, &self.body.locals).ty;
        // What's in the way: the last reference, pointer, or index the place goes through.
        let last = place
            .projection
            .iter()
            .rposition(|p| matches!(p, Proj::Deref | Proj::Index(_)))
            .expect("the place goes through one");
        let base = Place {
            local: place.local,
            projection: place.projection[..last].to_vec(),
        };
        let base_ty = base.ty(tcx, &self.body.locals).ty;
        let behind = match (&place.projection[last], tcx.kind(base_ty)) {
            (Proj::Deref, _)
                if base.projection.is_empty() && self.globals.contains_key(&base.local) =>
            {
                format!("static `{}`", tcx.def_name(self.globals[&base.local]))
            }
            (Proj::Deref, TyKind::Ref(Mutability::Const, _)) => {
                "a value behind a `&` reference".to_string()
            }
            (Proj::Deref, TyKind::Ref(Mutability::Mut, _)) => {
                "a value behind a `&mut` reference".to_string()
            }
            (Proj::Deref, _) => "a value behind a pointer".to_string(),
            _ => format!("an element of `{}`", tcx.ty_to_string(base_ty)),
        };
        self.emit(
            Diag::error(format!("cannot move out of {behind}"))
                .code("E0507")
                .primary(
                    span,
                    format!("move occurs because the value has type `{}`, which doesn't implement `Copy`", tcx.ty_to_string(ty)),
                )
                .note("moving it would leave it without a value while something else still has it"),
        );
    }

    /// Moving `path` out of something bigger, which mustn't have a `Drop` of its own: its
    /// `drop` would need all of it.
    fn move_out_of_drop(&mut self, path: PathId, place: &Place, span: Span) {
        let tcx = self.tcx;
        for ancestor in self.paths.ancestors(path) {
            let ty = self.paths.place(ancestor).ty(tcx, &self.body.locals).ty;
            if !tcx.has_drop_impl(ty, span) {
                continue;
            }
            if !self.report || !self.reported_spans.insert(span) {
                return;
            }
            let field_ty = place.ty(tcx, &self.body.locals).ty;
            self.emit(
                Diag::error(format!(
                    "cannot move out of type `{}`, which implements the `Drop` trait",
                    tcx.ty_to_string(ty)
                ))
                .code("E0509")
                .primary(
                    span,
                    format!("move occurs because the value has type `{}`, which doesn't implement `Copy`", tcx.ty_to_string(field_ty)),
                )
                .note("its `drop` needs all of it, so no part can be moved out"),
            );
            return;
        }
    }

    /// The name and declaration of `local`, if it's a variable no mistake has been
    /// reported for yet, and mistakes are being reported. Temporaries are made by the
    /// compiler, which always gives them values before using them.
    fn first_mistake(&mut self, local: Local) -> Option<(crate::symbol::Symbol, Span)> {
        let decl = &self.body.locals[local];
        let var = decl.var?;
        if !self.report || !self.reported.insert(local) {
            return None;
        }
        Some((var.name, decl.span))
    }

    /// `path` as written: the variable, then the fields.
    fn describe(&self, path: PathId) -> String {
        let tcx = self.tcx;
        let data = &self.paths.paths[path];
        let mut out = match self.body.locals[data.local].var {
            Some(var) => var.name.as_str().to_string(),
            None => "value".to_string(),
        };
        let mut place = Place::local(data.local);
        for proj in &data.projection {
            let place_ty = place.ty(tcx, &self.body.locals);
            if let Proj::Field(i, _) = *proj {
                out.push('.');
                out.push_str(&self.field_name(place_ty.ty, place_ty.variant, i));
            }
            place = place.project(proj.clone());
        }
        out
    }

    fn field_name(&self, ty: Ty, variant: Option<u32>, i: u32) -> String {
        let tcx = self.tcx;
        if !matches!(tcx.kind(ty), TyKind::Adt(_)) {
            return i.to_string();
        }
        let Ok(fields) = tcx.adt_fields(ty, self.body.span) else {
            return i.to_string();
        };
        let field = match (&*fields, variant) {
            (AdtFields::Struct(fields), _) => fields.get(i as usize),
            (AdtFields::Enum(info), Some(v)) => info.variants[v as usize].fields.get(i as usize),
            (AdtFields::Enum(_), None) => None,
        };
        field.map_or_else(|| i.to_string(), |f| f.name.symbol.as_str().to_string())
    }

    /// Where a move of `path`, or of something it overlaps, happens: the nearest before
    /// `span` in the source, or else the first.
    fn move_site(&self, path: PathId, span: Span) -> Option<Span> {
        let mut sites = vec![];
        let mut visit = |op: &Operand, at: Span| {
            if let Operand::Move(place) = op {
                let (p, indirect) = self.paths.find(place);
                if !indirect && self.paths.related(p, path) {
                    sites.push(at);
                }
            }
        };
        for block in self.body.blocks.iter() {
            for stmt in &block.stmts {
                if let StatementKind::Assign(_, rvalue) = &stmt.kind {
                    for_each_operand_in_rvalue(rvalue, &mut |op| visit(op, stmt.span));
                }
            }
            let at = block.terminator.span;
            match &block.terminator.kind {
                TerminatorKind::Call { func, args, .. } => {
                    visit(func, at);
                    args.iter().for_each(|op| visit(op, at));
                }
                TerminatorKind::SwitchInt { discr, .. } => visit(discr, at),
                _ => {}
            }
        }
        let before = sites
            .iter()
            .copied()
            .filter(|s| s.lo() < span.lo())
            .max_by_key(|s| s.lo());
        before.or_else(|| sites.into_iter().min_by_key(|s| s.lo()))
    }

    /// The earliest assignment of all of `local` in the source, other than the one at `span`.
    fn other_assignment(&self, local: Local, span: Span) -> Option<Span> {
        self.body
            .blocks
            .iter()
            .flat_map(|b| &b.stmts)
            .filter_map(|stmt| match &stmt.kind {
                StatementKind::Assign(place, _)
                    if place.local == local && place.projection.is_empty() =>
                {
                    Some(stmt.span)
                }
                _ => None,
            })
            .filter(|&s| s != span)
            .min_by_key(|s| s.lo())
    }

    fn emit(&mut self, diag: Diag) {
        self.tcx.dcx.emit(diag);
        self.failed = true;
    }
}

fn for_each_operand_in_rvalue(rvalue: &Rvalue, f: &mut impl FnMut(&Operand)) {
    match rvalue {
        Rvalue::Use(op)
        | Rvalue::UnaryOp(_, op)
        | Rvalue::Cast(_, op, _)
        | Rvalue::Repeat(op, _) => f(op),
        Rvalue::BinaryOp(_, a, b) | Rvalue::CheckedBinaryOp(_, a, b) => {
            f(a);
            f(b);
        }
        Rvalue::Aggregate(_, ops) | Rvalue::Build(_, ops) => ops.iter().for_each(f),
        Rvalue::Ref(..) | Rvalue::Discriminant(_) | Rvalue::Len(_) | Rvalue::Global(_) => {}
    }
}
