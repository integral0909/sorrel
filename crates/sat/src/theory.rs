//! The interface between the SAT core and theory solvers (DPLL(T)).
//!
//! The SAT solver owns the Boolean assignment. A theory sees each newly
//! assigned literal once, may propagate literals or report a conflict, and
//! is told when the solver opens or closes decision levels. When the
//! Boolean assignment is complete the solver calls
//! [`Theory::final_check`], where a theory can accept the assignment, report
//! a conflict, or add lemmas (possibly over fresh variables).

use crate::lit::{LBool, Lit, Var};

/// Scratch space a theory writes its answers into.
pub struct TheoryCtx<'a> {
    assigns: &'a [LBool],
    num_vars: usize,
    pub(crate) props: Vec<Lit>,
    pub(crate) conflict: Option<Vec<Lit>>,
    pub(crate) lemmas: Vec<(Vec<Lit>, bool)>,
    pub(crate) new_vars: usize,
    pub(crate) phases: Vec<(Var, bool)>,
}

impl<'a> TheoryCtx<'a> {
    pub(crate) fn new(assigns: &'a [LBool], scratch: Vec<Lit>) -> TheoryCtx<'a> {
        TheoryCtx {
            assigns,
            num_vars: assigns.len(),
            props: scratch,
            conflict: None,
            lemmas: Vec::new(),
            new_vars: 0,
            phases: Vec::new(),
        }
    }

    /// Current value of a literal.
    pub fn value(&self, l: Lit) -> LBool {
        let i = l.var().index();
        if i >= self.assigns.len() {
            return LBool::Undef;
        }
        let v = self.assigns[i];
        if l.is_positive() {
            v
        } else {
            !v
        }
    }

    /// Propagates `l`. The solver will ask [`Theory::explain`] for its
    /// reason only if it needs one.
    pub fn propagate(&mut self, l: Lit) {
        self.props.push(l);
    }

    /// Reports a conflict: a clause whose literals are all false.
    pub fn conflict(&mut self, clause: Vec<Lit>) {
        if self.conflict.is_none() {
            self.conflict = Some(clause);
        }
    }

    pub fn has_conflict(&self) -> bool {
        self.conflict.is_some()
    }

    /// Adds a theory-valid clause. Permanent lemmas are never removed by
    /// clause database reduction; use them for definitions of new atoms.
    pub fn lemma(&mut self, clause: Vec<Lit>, permanent: bool) {
        self.lemmas.push((clause, permanent));
    }

    /// Suggests the polarity the solver should try first for `v`.
    pub fn set_phase(&mut self, v: Var, positive: bool) {
        self.phases.push((v, positive));
    }

    /// Allocates a fresh variable that the theory may use in lemmas.
    pub fn new_var(&mut self) -> Var {
        let v = Var((self.num_vars + self.new_vars) as u32);
        self.new_vars += 1;
        v
    }
}

/// A theory solver plugged into the CDCL search.
pub trait Theory {
    /// Return false to skip literal notifications (pure SAT).
    fn wants_assignments(&self) -> bool {
        true
    }

    /// Called when the SAT solver opens a new decision level.
    fn push_level(&mut self) {}

    /// Called when the SAT solver backtracks to `level` (the number of
    /// decision levels that remain open).
    fn backtrack(&mut self, _level: usize) {}

    /// Newly assigned literals, in trail order.
    fn assert_lits(&mut self, lits: &[Lit], ctx: &mut TheoryCtx);

    /// Called on a complete Boolean assignment.
    fn final_check(&mut self, _ctx: &mut TheoryCtx) {}

    /// Pushes literals that are currently true and together imply `lit`,
    /// which the theory propagated earlier. All of them must have been
    /// assigned before `lit`.
    fn explain(&mut self, _lit: Lit, _out: &mut Vec<Lit>) {
        panic!("theory propagated a literal but cannot explain it");
    }
}

/// The empty theory used for pure SAT solving.
pub struct NoTheory;

impl Theory for NoTheory {
    fn wants_assignments(&self) -> bool {
        false
    }

    fn assert_lits(&mut self, _lits: &[Lit], _ctx: &mut TheoryCtx) {}
}
