//! Building MIR from the HIR of a type-checked function instance.
//!
//! The builder walks the body once, keeping a *current block* that statements are added to.
//! A jump ends the current block; code after something that never finishes, like `return`,
//! goes in a new block nothing jumps to, and [`Builder::finish`] removes those.
//!
//! # Scopes and cleanups
//!
//! Each block, loop iteration, and `match` arm is a scope, with a list of *cleanups*, run
//! newest first when it's left: the end of a variable's storage, and the code of each `defer`
//! in it. A block's end runs its own; `break`, `continue`, and `return` run those of every
//! scope they leave. The deferred code is lowered again at each of those places, so each
//! path through the function has its own copy.

mod expr;
mod pat;

use std::collections::HashMap;

use crate::{
    diagnostics::{Diag, ErrorReported},
    eval::{self, EvalResult, Evaluator},
    hir::{DefKind, ExprId, PatId, PatKind, visit},
    index::{Idx, IndexVec},
    mir::{
        BlockData, BlockId, Body, Local, LocalDecl, Operand, Place, RETURN_PLACE, Rvalue,
        START_BLOCK, ScopeData, ScopeId, Statement, StatementKind, Terminator, TerminatorKind,
        VarInfo,
    },
    span::Span,
    tcx::TyCtxt,
    ty::{Instance, Ty},
    typeck::TypeckResults,
};

/// Builds the MIR for `inst`, which the type checker checked as `r`: a function instance,
/// or code run while compiling that isn't a function, like a global's initializer, which
/// is built as a function with no parameters returning its value.
pub fn build(tcx: &TyCtxt<'_>, inst: &Instance, r: &TypeckResults) -> Result<Body, ErrorReported> {
    let hir = tcx.hir;
    let kind = &hir.def(inst.def).kind;
    let (runtime_params, body): (Vec<_>, _) = match kind {
        _ if let Some(c) = inst.expr => (vec![], c.expr),
        DefKind::Fn(f) => (
            f.runtime_params(inst.generics.len()).collect(),
            f.body.expect("only functions with bodies are built"),
        ),
        _ => (
            vec![],
            kind.const_body().expect("only code that runs has MIR").0,
        ),
    };
    let span = match inst.expr {
        Some(c) => hir.expr(c.expr).span,
        None => hir.def(inst.def).span,
    };
    let mut b = Builder {
        tcx,
        inst,
        r,
        locals: IndexVec::new(),
        scope_data: IndexVec::new(),
        blocks: vec![],
        cur: START_BLOCK,
        vars: HashMap::new(),
        guard_places: HashMap::new(),
        scopes: vec![],
        breakables: HashMap::new(),
        return_block: START_BLOCK,
        unreachable_block: None,
        failed: false,
    };
    let start = b.new_block();
    debug_assert_eq!(start, START_BLOCK);
    b.return_block = b.new_block();
    b.blocks[b.return_block.index()].terminator = Some(Terminator {
        kind: TerminatorKind::Return,
        span,
    });

    let ret_ty = r.ret_ty.expect("a checked function's signature is known");
    b.locals.push(LocalDecl {
        ty: ret_ty,
        var: None,
        span,
    });
    let outer = b.push_scope(span);

    // The arguments, `_1` to `_n`. One that's a name is that variable; another pattern is
    // matched against it.
    let mut destructured = vec![];
    for (param, &ty) in runtime_params.iter().zip(&r.param_tys) {
        let pat = hir.pat(param.pat);
        let var = match pat.kind {
            PatKind::Binding {
                mutability, name, ..
            } => Some(VarInfo {
                name: name.symbol,
                mutable: mutability == crate::ast::Mutability::Mut,
                scope: outer,
            }),
            _ => None,
        };
        let local = b.locals.push(LocalDecl {
            ty,
            var,
            span: pat.span,
        });
        // What's left of an argument is dropped as the function ends.
        if tcx.needs_drop(ty, pat.span) {
            let scope = b.scopes.last_mut().expect("in the function's scope");
            scope.cleanups.push(Cleanup::StorageDead(local));
        }
        if var.is_some() {
            b.vars.insert(param.pat, local);
        } else {
            destructured.push((param.pat, local, ty));
        }
    }
    for (pat, local, ty) in destructured {
        let fail = b.unreachable_block();
        b.match_pat(pat, Place::local(local), ty, fail);
    }

    b.expr_into(Some(&Place::local(RETURN_PLACE)), body);
    b.pop_scope(span);
    let ret = b.return_block;
    b.goto(span, ret);
    if b.failed {
        return Err(ErrorReported);
    }
    Ok(b.finish(runtime_params.len(), span))
}

pub(super) struct Builder<'a, 'tcx> {
    tcx: &'a TyCtxt<'tcx>,
    inst: &'a Instance,
    r: &'a TypeckResults,
    locals: IndexVec<Local, LocalDecl>,
    scope_data: IndexVec<ScopeId, ScopeData>,
    blocks: Vec<PendingBlock>,
    /// The block statements go in.
    cur: BlockId,
    /// The local of each variable, by its binding.
    vars: HashMap<PatId, Local>,
    /// While a match guard runs, where the values of the names it hasn't bound yet are:
    /// see [`match_pat_guarded`](Builder::match_pat_guarded).
    guard_places: HashMap<PatId, Place>,
    /// The scopes the current code is in, innermost last.
    scopes: Vec<Scope>,
    /// Where `break` and `continue` go, by the loop or labeled block.
    breakables: HashMap<ExprId, Breakable>,
    /// The block that returns, which `return` and the body's end go to.
    return_block: BlockId,
    unreachable_block: Option<BlockId>,
    /// Whether an error has been reported, so there's no body to give.
    failed: bool,
}

struct PendingBlock {
    stmts: Vec<Statement>,
    terminator: Option<Terminator>,
}

#[derive(Clone)]
struct Scope {
    id: ScopeId,
    cleanups: Vec<Cleanup>,
    /// A statement's scope, for the temporaries it makes, which are dropped at its end. It
    /// has no variables: those are in the block's scope.
    temps_only: bool,
}

#[derive(Clone, PartialEq)]
enum Cleanup {
    StorageDead(Local),
    /// The deferred expression of a `defer`.
    Defer(ExprId),
}

#[derive(Clone)]
struct Breakable {
    /// How many scopes there were outside the loop or block: those `break` stays in.
    depth: usize,
    break_to: BlockId,
    /// For a loop, where `continue` goes.
    continue_to: Option<BlockId>,
    /// Where the value of the loop or block goes, if anywhere.
    dest: Option<Place>,
}

impl Builder<'_, '_> {
    fn error(&mut self, diag: Diag) {
        self.tcx.dcx.emit(diag);
        self.failed = true;
    }

    /// Runs `f` in an evaluator for this instance, with its compile-time locals bound.
    /// `None` if it failed, which has been reported.
    fn eval<T>(&mut self, f: impl FnOnce(&mut Evaluator<'_, '_>) -> EvalResult<T>) -> Option<T> {
        let mut ev = Evaluator::new(self.tcx, self.inst);
        for (&pat, value) in &self.r.comptime_locals {
            ev.bind_local(pat, value.clone());
        }
        let result = f(&mut ev).ok();
        self.failed |= result.is_none();
        result
    }

    // -----------------------------------------------------------------------------------------
    // Blocks and statements
    // -----------------------------------------------------------------------------------------

    fn new_block(&mut self) -> BlockId {
        self.blocks.push(PendingBlock {
            stmts: vec![],
            terminator: None,
        });
        BlockId::new(self.blocks.len() - 1)
    }

    fn push_stmt(&mut self, span: Span, kind: StatementKind) {
        self.blocks[self.cur.index()]
            .stmts
            .push(Statement { kind, span });
    }

    fn assign(&mut self, span: Span, place: Place, rvalue: Rvalue) {
        self.push_stmt(span, StatementKind::Assign(place, Box::new(rvalue)));
    }

    /// Stores `rvalue` in `dest`, if the value is wanted.
    fn write(&mut self, dest: Option<&Place>, rvalue: Rvalue, span: Span) {
        if let Some(dest) = dest {
            self.assign(span, dest.clone(), rvalue);
        }
    }

    fn write_unit(&mut self, dest: Option<&Place>, span: Span) {
        self.write(dest, Rvalue::Use(Operand::Const(eval::Value::UNIT)), span);
    }

    /// Ends the current block.
    fn terminate(&mut self, span: Span, kind: TerminatorKind) {
        let block = &mut self.blocks[self.cur.index()];
        debug_assert!(block.terminator.is_none(), "{} is ended twice", self.cur);
        block.terminator = Some(Terminator { kind, span });
    }

    fn goto(&mut self, span: Span, target: BlockId) {
        self.terminate(span, TerminatorKind::Goto(target));
    }

    /// Goes to `if_true` or `if_false` by the `bool` `cond`.
    fn branch(&mut self, span: Span, cond: Operand, if_true: BlockId, if_false: BlockId) {
        self.terminate(
            span,
            TerminatorKind::SwitchInt {
                discr: cond,
                targets: vec![(0.into(), if_false)],
                otherwise: if_true,
            },
        );
    }

    /// Continues in a new block, which nothing jumps to: after code that never finishes.
    fn diverge(&mut self) {
        self.cur = self.new_block();
    }

    /// A block that can't be reached, for a pattern's tests to fail to when they can't.
    fn unreachable_block(&mut self) -> BlockId {
        if let Some(block) = self.unreachable_block {
            return block;
        }
        let block = self.new_block();
        self.blocks[block.index()].terminator = Some(Terminator {
            kind: TerminatorKind::Unreachable,
            span: self.tcx.hir.def(self.inst.def).span,
        });
        self.unreachable_block = Some(block);
        block
    }

    // -----------------------------------------------------------------------------------------
    // Locals
    // -----------------------------------------------------------------------------------------

    /// A new temporary. If its type needs dropping, whatever is left in it is dropped when
    /// the innermost scope ends: for a temporary made by a statement, at the statement's end.
    fn temp(&mut self, ty: Ty, span: Span) -> Local {
        let local = self.locals.push(LocalDecl {
            ty,
            var: None,
            span,
        });
        if self.tcx.needs_drop(ty, span) {
            let scope = self
                .scopes
                .last_mut()
                .expect("temporaries are made in a scope");
            scope.cleanups.push(Cleanup::StorageDead(local));
        }
        local
    }

    /// The local for the variable bound by `pat`, made if it hasn't been.
    fn var_local(&mut self, pat: PatId) -> Local {
        if let Some(&local) = self.vars.get(&pat) {
            return local;
        }
        let hir = self.tcx.hir;
        let PatKind::Binding {
            mutability, name, ..
        } = hir.pat(pat).kind
        else {
            unreachable!("variables are bound by names");
        };
        let ty = *self
            .r
            .local_tys
            .get(&pat)
            .expect("every binding has a type");
        let scope = self.scopes.last().expect("variables are in a scope").id;
        let local = self.locals.push(LocalDecl {
            ty,
            var: Some(VarInfo {
                name: name.symbol,
                mutable: mutability == crate::ast::Mutability::Mut,
                scope,
            }),
            span: name.span,
        });
        self.vars.insert(pat, local);
        local
    }

    /// Starts `local`'s storage, to end with the current scope (a statement's scope is only
    /// for its temporaries: a variable it declares lasts to the end of the block).
    fn storage_live(&mut self, local: Local, span: Span) {
        self.push_stmt(span, StatementKind::StorageLive(local));
        let scope = self
            .scopes
            .iter_mut()
            .rev()
            .find(|s| !s.temps_only)
            .expect("variables are in a scope");
        let dead = Cleanup::StorageDead(local);
        if !scope.cleanups.contains(&dead) {
            scope.cleanups.push(dead);
        }
    }

    /// The bindings `pat` declares, each once (in an or-pattern, the first alternative's).
    fn bindings(&self, pat: PatId) -> Vec<PatId> {
        let hir = self.tcx.hir;
        let mut found = vec![];
        visit::walk_pat(hir, pat, &mut |node| {
            if let visit::Node::Pat(p) = node
                && let PatKind::Binding { canonical, .. } = hir.pat(p).kind
                && canonical == p
            {
                found.push(p);
            }
        });
        found
    }

    // -----------------------------------------------------------------------------------------
    // Scopes
    // -----------------------------------------------------------------------------------------

    fn push_scope(&mut self, span: Span) -> ScopeId {
        let parent = self.scopes.last().map(|s| s.id);
        let id = self.scope_data.push(ScopeData { parent, span });
        self.scopes.push(Scope {
            id,
            cleanups: vec![],
            temps_only: false,
        });
        id
    }

    /// Enters the scope of a statement, whose temporaries are dropped at its end.
    fn push_temp_scope(&mut self) {
        let id = self.scopes.last().expect("statements are in a block").id;
        self.scopes.push(Scope {
            id,
            cleanups: vec![],
            temps_only: true,
        });
    }

    /// Leaves the innermost scope at the end of its code, running its cleanups.
    fn pop_scope(&mut self, span: Span) {
        let depth = self.scopes.len() - 1;
        self.exit_scopes(depth, span);
        self.scopes.pop();
    }

    /// Runs the cleanups of every scope from the innermost out to the first `depth`, which
    /// stay, for code jumping out of them. The scopes are still there afterwards, for the
    /// code that doesn't.
    fn exit_scopes(&mut self, depth: usize, span: Span) {
        let saved = self.scopes.clone();
        for i in (depth..saved.len()).rev() {
            for (j, cleanup) in saved[i].cleanups.iter().enumerate().rev() {
                match *cleanup {
                    Cleanup::StorageDead(local) => {
                        if self.tcx.needs_drop(self.locals[local].ty, span) {
                            let next = self.new_block();
                            let place = Place::local(local);
                            self.terminate(
                                span,
                                TerminatorKind::Drop {
                                    place,
                                    target: next,
                                },
                            );
                            self.cur = next;
                        }
                        self.push_stmt(span, StatementKind::StorageDead(local));
                    }
                    Cleanup::Defer(body) => {
                        // The deferred code runs in the scope it was deferred in, as it was
                        // then: what came after it is gone.
                        self.scopes = saved[..=i].to_vec();
                        self.scopes[i].cleanups.truncate(j);
                        self.expr_into(None, body);
                    }
                }
            }
        }
        self.scopes = saved;
    }

    // -----------------------------------------------------------------------------------------
    // The end
    // -----------------------------------------------------------------------------------------

    /// The finished body, tidied by [`simplify`](crate::mir::simplify::simplify). A block
    /// left without a terminator is one nothing reaches.
    fn finish(self, arg_count: usize, span: Span) -> Body {
        let blocks = self
            .blocks
            .into_iter()
            .map(|b| BlockData {
                stmts: b.stmts,
                terminator: b.terminator.unwrap_or(Terminator {
                    kind: TerminatorKind::Unreachable,
                    span,
                }),
            })
            .collect();
        let mut body = Body {
            inst: self.inst.clone(),
            span,
            locals: self.locals,
            arg_count,
            scopes: self.scope_data,
            blocks,
        };
        crate::mir::simplify::simplify(&mut body);
        body
    }
}
