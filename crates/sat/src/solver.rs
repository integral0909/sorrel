//! A conflict-driven clause learning (CDCL) SAT solver.
//!
//! Main parts:
//! - two-watched-literal propagation with blocker literals,
//! - VSIDS decisions with phase saving,
//! - first-UIP learning with recursive clause minimization,
//! - LBD-based learnt clause reduction,
//! - glucose-style (EMA of LBD) or Luby restarts,
//! - solving under assumptions with final-conflict cores,
//! - DRAT proof logging,
//! - a DPLL(T) hook (see [`crate::theory`]).

use crate::heap::VarHeap;
use crate::lit::{LBool, Lit, Var};
use crate::theory::{NoTheory, Theory, TheoryCtx};
use std::io::Write;
use std::time::Instant;

const NO_REASON: u32 = u32::MAX;
const THEORY_REASON: u32 = u32::MAX - 1;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum SolveResult {
    Sat,
    Unsat,
    Unknown,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum RestartPolicy {
    /// Restart when the recent average LBD exceeds the long-run average.
    Glucose,
    /// Restart after `luby(i) * unit` conflicts.
    Luby,
}

#[derive(Clone, Debug)]
pub struct Config {
    pub restart: RestartPolicy,
    pub luby_unit: u64,
    pub var_decay: f64,
    pub clause_decay: f64,
    pub reduce_first: u64,
    pub reduce_inc: u64,
    pub minimize: bool,
    pub phase_saving: bool,
}

impl Default for Config {
    fn default() -> Config {
        Config {
            restart: RestartPolicy::Glucose,
            luby_unit: 100,
            var_decay: 0.95,
            clause_decay: 0.999,
            reduce_first: 2000,
            reduce_inc: 300,
            minimize: true,
            phase_saving: true,
        }
    }
}

#[derive(Clone, Debug, Default)]
pub struct Stats {
    pub conflicts: u64,
    pub decisions: u64,
    pub propagations: u64,
    pub restarts: u64,
    pub reductions: u64,
    pub learnt_clauses: u64,
    pub learnt_literals: u64,
    pub minimized_literals: u64,
    pub deleted_clauses: u64,
    pub theory_propagations: u64,
    pub theory_conflicts: u64,
    pub theory_lemmas: u64,
    pub final_checks: u64,
}

struct Clause {
    lits: Vec<Lit>,
    learnt: bool,
    deleted: bool,
    lbd: u32,
    activity: f32,
}

#[derive(Clone, Copy)]
struct Watcher {
    cref: u32,
    blocker: Lit,
}

enum Outcome {
    Ok,
    Conflict(u32),
    Unsat,
}

pub struct Solver {
    pub config: Config,
    pub stats: Stats,
    clauses: Vec<Clause>,
    free: Vec<u32>,
    learnts: Vec<u32>,
    watches: Vec<Vec<Watcher>>,
    assigns: Vec<LBool>,
    level: Vec<u32>,
    reason: Vec<u32>,
    trail: Vec<Lit>,
    trail_lim: Vec<usize>,
    qhead: usize,
    theory_head: usize,
    activity: Vec<f64>,
    var_inc: f64,
    cla_inc: f32,
    heap: VarHeap,
    polarity: Vec<bool>,
    seen: Vec<u8>,
    level_stamp: Vec<u64>,
    stamp: u64,
    toclear: Vec<Lit>,
    ok: bool,
    assumptions: Vec<Lit>,
    core: Vec<Lit>,
    model: Vec<LBool>,
    proof: Option<Box<dyn Write>>,
    deadline: Option<Instant>,
    next_reduce: u64,
    reduce_count: u64,
    ema_fast: f64,
    ema_slow: f64,
    conflicts_since_restart: u64,
    luby_index: u64,
    scratch: Vec<Lit>,
    /// Theory lemmas not yet added (kept across early returns so that
    /// permanent definitions are never lost).
    deferred: Vec<(Vec<Lit>, bool)>,
}

impl Default for Solver {
    fn default() -> Self {
        Solver::new()
    }
}

/// The Luby sequence 1,1,2,1,1,2,4,... (index from 0).
pub fn luby(mut x: u64) -> u64 {
    let mut size = 1u64;
    let mut seq = 0u32;
    while size < x + 1 {
        seq += 1;
        size = 2 * size + 1;
    }
    while size - 1 != x {
        size = (size - 1) >> 1;
        seq -= 1;
        x %= size;
    }
    1u64 << seq
}

impl Solver {
    pub fn new() -> Solver {
        Solver::with_config(Config::default())
    }

    pub fn with_config(config: Config) -> Solver {
        let next_reduce = config.reduce_first;
        Solver {
            config,
            stats: Stats::default(),
            clauses: Vec::new(),
            free: Vec::new(),
            learnts: Vec::new(),
            watches: Vec::new(),
            assigns: Vec::new(),
            level: Vec::new(),
            reason: Vec::new(),
            trail: Vec::new(),
            trail_lim: Vec::new(),
            qhead: 0,
            theory_head: 0,
            activity: Vec::new(),
            var_inc: 1.0,
            cla_inc: 1.0,
            heap: VarHeap::new(),
            polarity: Vec::new(),
            seen: Vec::new(),
            level_stamp: vec![0],
            stamp: 0,
            toclear: Vec::new(),
            ok: true,
            assumptions: Vec::new(),
            core: Vec::new(),
            model: Vec::new(),
            proof: None,
            deadline: None,
            next_reduce,
            reduce_count: 0,
            ema_fast: 0.0,
            ema_slow: 0.0,
            conflicts_since_restart: 0,
            luby_index: 0,
            scratch: Vec::new(),
            deferred: Vec::new(),
        }
    }

    /// Enables DRAT proof logging. Only meaningful without a theory.
    pub fn set_proof(&mut self, w: Box<dyn Write>) {
        self.proof = Some(w);
    }

    pub fn take_proof(&mut self) -> Option<Box<dyn Write>> {
        if let Some(p) = self.proof.as_mut() {
            let _ = p.flush();
        }
        self.proof.take()
    }

    pub fn set_deadline(&mut self, deadline: Option<Instant>) {
        self.deadline = deadline;
    }

    pub fn num_vars(&self) -> usize {
        self.assigns.len()
    }

    pub fn num_clauses(&self) -> usize {
        self.clauses.len() - self.free.len()
    }

    pub fn num_learnts(&self) -> usize {
        self.learnts.len()
    }

    pub fn is_ok(&self) -> bool {
        self.ok
    }

    pub fn new_var(&mut self) -> Var {
        let v = self.assigns.len();
        self.assigns.push(LBool::Undef);
        self.level.push(0);
        self.reason.push(NO_REASON);
        self.activity.push(0.0);
        self.polarity.push(false);
        self.seen.push(0);
        self.watches.push(Vec::new());
        self.watches.push(Vec::new());
        self.heap.insert(v as u32, &self.activity);
        Var(v as u32)
    }

    pub fn ensure_vars(&mut self, n: usize) {
        while self.num_vars() < n {
            self.new_var();
        }
    }

    /// Sets the initial phase of a variable.
    pub fn set_phase(&mut self, v: Var, positive: bool) {
        self.polarity[v.index()] = positive;
    }

    pub fn value_lit(&self, l: Lit) -> LBool {
        let v = self.assigns[l.var().index()];
        if l.is_positive() {
            v
        } else {
            !v
        }
    }

    /// Value of a variable in the last model.
    pub fn model_value(&self, v: Var) -> LBool {
        self.model.get(v.index()).copied().unwrap_or(LBool::Undef)
    }

    pub fn model_lit(&self, l: Lit) -> bool {
        let v = self.model_value(l.var());
        (v == LBool::True) == l.is_positive()
    }

    pub fn model(&self) -> &[LBool] {
        &self.model
    }

    /// The subset of assumptions responsible for the last UNSAT answer.
    pub fn unsat_core(&self) -> &[Lit] {
        &self.core
    }

    /// Literals fixed at decision level zero.
    pub fn fixed_literals(&self) -> Vec<Lit> {
        let end = self.trail_lim.first().copied().unwrap_or(self.trail.len());
        self.trail[..end].to_vec()
    }

    fn decision_level(&self) -> usize {
        self.trail_lim.len()
    }

    fn lit_value(&self, l: Lit) -> LBool {
        self.value_lit(l)
    }

    fn log_add(&mut self, lits: &[Lit]) {
        if let Some(p) = self.proof.as_mut() {
            let mut s = String::new();
            for l in lits {
                s.push_str(&l.to_dimacs().to_string());
                s.push(' ');
            }
            s.push_str("0\n");
            let _ = p.write_all(s.as_bytes());
        }
    }

    fn log_del(&mut self, lits: &[Lit]) {
        if let Some(p) = self.proof.as_mut() {
            let mut s = String::from("d ");
            for l in lits {
                s.push_str(&l.to_dimacs().to_string());
                s.push(' ');
            }
            s.push_str("0\n");
            let _ = p.write_all(s.as_bytes());
        }
    }

    fn alloc(&mut self, lits: Vec<Lit>, learnt: bool, lbd: u32) -> u32 {
        let c = Clause {
            lits,
            learnt,
            deleted: false,
            lbd,
            activity: 0.0,
        };
        let cref = if let Some(i) = self.free.pop() {
            self.clauses[i as usize] = c;
            i
        } else {
            self.clauses.push(c);
            (self.clauses.len() - 1) as u32
        };
        if learnt {
            self.learnts.push(cref);
        }
        cref
    }

    fn attach(&mut self, cref: u32) {
        let c = &self.clauses[cref as usize];
        let (a, b) = (c.lits[0], c.lits[1]);
        self.watches[a.index()].push(Watcher { cref, blocker: b });
        self.watches[b.index()].push(Watcher { cref, blocker: a });
    }

    fn enqueue(&mut self, l: Lit, reason: u32) {
        let v = l.var().index();
        debug_assert_eq!(self.assigns[v], LBool::Undef);
        self.assigns[v] = LBool::from_bool(l.is_positive());
        self.level[v] = self.decision_level() as u32;
        self.reason[v] = reason;
        self.trail.push(l);
    }

    /// Adds a clause at decision level zero. Returns false if the formula
    /// became trivially unsatisfiable.
    pub fn add_clause(&mut self, lits: &[Lit]) -> bool {
        if self.decision_level() > 0 {
            self.cancel_until(&mut NoTheory, 0);
        }
        if !self.ok {
            return false;
        }
        let max_var = lits.iter().map(|l| l.var().index() + 1).max().unwrap_or(0);
        self.ensure_vars(max_var);
        let mut c: Vec<Lit> = lits.to_vec();
        c.sort();
        c.dedup();
        for w in c.windows(2) {
            if w[0] == !w[1] {
                return true;
            }
        }
        if c.iter().any(|&l| self.lit_value(l) == LBool::True) {
            return true;
        }
        let before = c.len();
        c.retain(|&l| self.lit_value(l) != LBool::False);
        if c.len() != before {
            self.log_add(&c);
        }
        match c.len() {
            0 => {
                self.ok = false;
                false
            }
            1 => {
                self.enqueue(c[0], NO_REASON);
                if self.propagate().is_some() {
                    self.ok = false;
                    self.log_add(&[]);
                    return false;
                }
                true
            }
            _ => {
                let cref = self.alloc(c, false, 0);
                self.attach(cref);
                true
            }
        }
    }

    /// Unit propagation over the clause database. Returns a conflicting
    /// clause, if any.
    fn propagate(&mut self) -> Option<u32> {
        let mut conflict = None;
        while self.qhead < self.trail.len() {
            let p = self.trail[self.qhead];
            self.qhead += 1;
            self.stats.propagations += 1;
            let false_lit = !p;
            let mut ws = std::mem::take(&mut self.watches[false_lit.index()]);
            let mut i = 0;
            let mut j = 0;
            while i < ws.len() {
                let w = ws[i];
                i += 1;
                if self.lit_value(w.blocker) == LBool::True {
                    ws[j] = w;
                    j += 1;
                    continue;
                }
                let cref = w.cref as usize;
                {
                    let lits = &mut self.clauses[cref].lits;
                    if lits[0] == false_lit {
                        lits.swap(0, 1);
                    }
                }
                let first = self.clauses[cref].lits[0];
                if first != w.blocker && self.lit_value(first) == LBool::True {
                    ws[j] = Watcher {
                        cref: w.cref,
                        blocker: first,
                    };
                    j += 1;
                    continue;
                }
                let len = self.clauses[cref].lits.len();
                let mut moved = false;
                for k in 2..len {
                    let l = self.clauses[cref].lits[k];
                    if self.lit_value(l) != LBool::False {
                        self.clauses[cref].lits.swap(1, k);
                        self.watches[l.index()].push(Watcher {
                            cref: w.cref,
                            blocker: first,
                        });
                        moved = true;
                        break;
                    }
                }
                if moved {
                    continue;
                }
                ws[j] = Watcher {
                    cref: w.cref,
                    blocker: first,
                };
                j += 1;
                if self.lit_value(first) == LBool::False {
                    conflict = Some(w.cref);
                    while i < ws.len() {
                        ws[j] = ws[i];
                        j += 1;
                        i += 1;
                    }
                    self.qhead = self.trail.len();
                } else {
                    self.enqueue(first, w.cref);
                }
            }
            ws.truncate(j);
            self.watches[false_lit.index()] = ws;
            if conflict.is_some() {
                break;
            }
        }
        conflict
    }

    fn cancel_until<T: Theory>(&mut self, theory: &mut T, level: usize) {
        if self.decision_level() <= level {
            return;
        }
        let lim = self.trail_lim[level];
        for i in (lim..self.trail.len()).rev() {
            let l = self.trail[i];
            let v = l.var().index();
            self.assigns[v] = LBool::Undef;
            self.reason[v] = NO_REASON;
            if self.config.phase_saving {
                self.polarity[v] = l.is_positive();
            }
            self.heap.insert(v as u32, &self.activity);
        }
        self.trail.truncate(lim);
        self.trail_lim.truncate(level);
        self.qhead = lim;
        self.theory_head = self.theory_head.min(lim);
        theory.backtrack(level);
    }

    fn new_decision_level<T: Theory>(&mut self, theory: &mut T) {
        self.trail_lim.push(self.trail.len());
        theory.push_level();
    }

    fn bump_var(&mut self, v: usize) {
        self.activity[v] += self.var_inc;
        if self.activity[v] > 1e100 {
            for a in self.activity.iter_mut() {
                *a *= 1e-100;
            }
            self.var_inc *= 1e-100;
        }
        self.heap.increased(v as u32, &self.activity);
    }

    fn bump_clause(&mut self, cref: u32) {
        let c = &mut self.clauses[cref as usize];
        if !c.learnt {
            return;
        }
        c.activity += self.cla_inc;
        if c.activity > 1e20 {
            for &r in &self.learnts {
                self.clauses[r as usize].activity *= 1e-20;
            }
            self.cla_inc *= 1e-20;
        }
    }

    /// Turns a lazily explained theory propagation into a reason clause.
    fn materialize<T: Theory>(&mut self, theory: &mut T, v: usize) -> u32 {
        let r = self.reason[v];
        if r != THEORY_REASON {
            return r;
        }
        let l = self.trail_lit_of(v);
        let mut expl = std::mem::take(&mut self.scratch);
        expl.clear();
        theory.explain(l, &mut expl);
        let mut lits = Vec::with_capacity(expl.len() + 1);
        lits.push(l);
        for &e in &expl {
            debug_assert_eq!(
                self.lit_value(e),
                LBool::True,
                "explanation literal not true"
            );
            if e.var().index() != v {
                lits.push(!e);
            }
        }
        self.scratch = expl;
        lits[1..].sort_by_key(|x| std::cmp::Reverse(self.level[x.var().index()]));
        lits.dedup();
        let lbd = lits.len() as u32;
        let cref = self.alloc(lits, true, lbd);
        if self.clauses[cref as usize].lits.len() >= 2 {
            self.attach(cref);
        }
        self.reason[v] = cref;
        cref
    }

    fn trail_lit_of(&self, v: usize) -> Lit {
        Var(v as u32).lit(self.assigns[v] == LBool::True)
    }

    fn compute_lbd(&mut self, lits: &[Lit]) -> u32 {
        self.stamp += 1;
        if self.level_stamp.len() <= self.decision_level() {
            self.level_stamp.resize(self.decision_level() + 1, 0);
        }
        let mut n = 0;
        for l in lits {
            let lv = self.level[l.var().index()] as usize;
            if self.level_stamp[lv] != self.stamp {
                self.level_stamp[lv] = self.stamp;
                n += 1;
            }
        }
        n
    }

    fn analyze<T: Theory>(&mut self, theory: &mut T, confl: u32) -> (Vec<Lit>, usize, u32) {
        let dl = self.decision_level() as u32;
        let mut learnt: Vec<Lit> = vec![Lit(0)];
        let mut path_c = 0usize;
        let mut p: Option<Lit> = None;
        let mut index = self.trail.len();
        let mut cref = confl;
        loop {
            self.bump_clause(cref);
            if self.clauses[cref as usize].learnt && self.clauses[cref as usize].lbd > 2 {
                let lits = self.clauses[cref as usize].lits.clone();
                let nl = self.compute_lbd(&lits);
                let c = &mut self.clauses[cref as usize];
                if nl + 1 < c.lbd {
                    c.lbd = nl;
                }
            }
            let start = if p.is_none() { 0 } else { 1 };
            let len = self.clauses[cref as usize].lits.len();
            for j in start..len {
                let q = self.clauses[cref as usize].lits[j];
                let v = q.var().index();
                if self.seen[v] == 0 && self.level[v] > 0 {
                    self.bump_var(v);
                    self.seen[v] = 1;
                    if self.level[v] >= dl {
                        path_c += 1;
                    } else {
                        learnt.push(q);
                    }
                }
            }
            loop {
                index -= 1;
                if self.seen[self.trail[index].var().index()] != 0 {
                    break;
                }
            }
            let pl = self.trail[index];
            p = Some(pl);
            let v = pl.var().index();
            self.seen[v] = 0;
            path_c -= 1;
            if path_c == 0 {
                break;
            }
            cref = self.materialize(theory, v);
            debug_assert!(cref != NO_REASON);
        }
        learnt[0] = !p.unwrap();

        // Recursive minimization.
        self.toclear.clear();
        self.toclear.extend_from_slice(&learnt);
        let before = learnt.len();
        if self.config.minimize {
            let mut abstract_levels = 0u32;
            for l in &learnt[1..] {
                abstract_levels |= 1 << (self.level[l.var().index()] & 31);
            }
            let mut keep = vec![learnt[0]];
            for &l in &learnt[1..] {
                let v = l.var().index();
                if self.reason[v] == NO_REASON || !self.lit_redundant(theory, l, abstract_levels) {
                    keep.push(l);
                }
            }
            learnt = keep;
        }
        self.stats.minimized_literals += (before - learnt.len()) as u64;
        for i in 0..self.toclear.len() {
            let v = self.toclear[i].var().index();
            self.seen[v] = 0;
        }
        self.toclear.clear();

        let bt = if learnt.len() == 1 {
            0
        } else {
            let mut max_i = 1;
            for i in 2..learnt.len() {
                if self.level[learnt[i].var().index()] > self.level[learnt[max_i].var().index()] {
                    max_i = i;
                }
            }
            learnt.swap(1, max_i);
            self.level[learnt[1].var().index()] as usize
        };
        let lbd = self.compute_lbd(&learnt);
        (learnt, bt, lbd)
    }

    fn lit_redundant<T: Theory>(&mut self, theory: &mut T, p: Lit, abstract_levels: u32) -> bool {
        let mut stack = vec![p];
        let top = self.toclear.len();
        while let Some(q) = stack.pop() {
            let cref = self.materialize(theory, q.var().index());
            let len = self.clauses[cref as usize].lits.len();
            for j in 1..len {
                let l = self.clauses[cref as usize].lits[j];
                let v = l.var().index();
                if self.seen[v] == 0 && self.level[v] > 0 {
                    if self.reason[v] != NO_REASON
                        && (1u32 << (self.level[v] & 31)) & abstract_levels != 0
                    {
                        self.seen[v] = 1;
                        stack.push(l);
                        self.toclear.push(l);
                    } else {
                        for k in top..self.toclear.len() {
                            let v = self.toclear[k].var().index();
                            self.seen[v] = 0;
                        }
                        self.toclear.truncate(top);
                        return false;
                    }
                }
            }
        }
        true
    }

    /// Computes the assumptions that imply `!p` (MiniSat's analyzeFinal).
    fn analyze_final<T: Theory>(&mut self, theory: &mut T, p: Lit) {
        self.core.clear();
        self.core.push(!p);
        if self.decision_level() == 0 {
            return;
        }
        self.seen[p.var().index()] = 1;
        let start = self.trail_lim[0];
        for i in (start..self.trail.len()).rev() {
            let l = self.trail[i];
            let v = l.var().index();
            if self.seen[v] == 0 {
                continue;
            }
            if self.reason[v] == NO_REASON {
                if self.level[v] > 0 {
                    self.core.push(l);
                }
            } else {
                let cref = self.materialize(theory, v);
                let len = self.clauses[cref as usize].lits.len();
                for j in 1..len {
                    let q = self.clauses[cref as usize].lits[j];
                    if self.level[q.var().index()] > 0 {
                        self.seen[q.var().index()] = 1;
                    }
                }
            }
            self.seen[v] = 0;
        }
        self.seen[p.var().index()] = 0;
        // `core` holds assumption literals (as assumed) that conflict.
        self.core.sort();
        self.core.dedup();
    }

    fn locked(&self, cref: u32) -> bool {
        let c = &self.clauses[cref as usize];
        let l = c.lits[0];
        self.lit_value(l) == LBool::True && self.reason[l.var().index()] == cref
    }

    fn reduce_db(&mut self) {
        self.stats.reductions += 1;
        let mut cands: Vec<u32> = self
            .learnts
            .iter()
            .copied()
            .filter(|&c| self.clauses[c as usize].lbd > 2 && !self.locked(c))
            .collect();
        cands.sort_by(|&a, &b| {
            let ca = &self.clauses[a as usize];
            let cb = &self.clauses[b as usize];
            cb.lbd.cmp(&ca.lbd).then(
                ca.activity
                    .partial_cmp(&cb.activity)
                    .unwrap_or(std::cmp::Ordering::Equal),
            )
        });
        let n = cands.len() / 2;
        for &c in &cands[..n] {
            self.delete_clause(c);
        }
        self.purge();
    }

    fn delete_clause(&mut self, cref: u32) {
        let lits = std::mem::take(&mut self.clauses[cref as usize].lits);
        self.log_del(&lits);
        self.clauses[cref as usize].deleted = true;
        self.stats.deleted_clauses += 1;
    }

    fn purge(&mut self) {
        let clauses = &self.clauses;
        for ws in self.watches.iter_mut() {
            ws.retain(|w| !clauses[w.cref as usize].deleted);
        }
        self.learnts.retain(|&c| !clauses[c as usize].deleted);
        for (i, c) in self.clauses.iter_mut().enumerate() {
            if c.deleted {
                c.deleted = false;
                c.learnt = false;
                c.lits = Vec::new();
                self.free.push(i as u32);
            }
        }
    }

    fn pick_branch(&mut self) -> Option<Lit> {
        while let Some(v) = self.heap.pop(&self.activity) {
            if self.assigns[v as usize] == LBool::Undef {
                return Some(Var(v).lit(self.polarity[v as usize]));
            }
        }
        None
    }

    fn timed_out(&self) -> bool {
        match self.deadline {
            Some(d) => Instant::now() >= d,
            None => false,
        }
    }

    /// Handles a conflicting clause: learn, backjump and assert.
    fn learn_from<T: Theory>(&mut self, theory: &mut T, confl: u32) -> bool {
        self.stats.conflicts += 1;
        self.conflicts_since_restart += 1;
        if self.decision_level() == 0 {
            return false;
        }
        // A clause can become conflicting below the current level when it
        // was propagated out of order; analysis needs a literal at the top.
        let ml = self.clauses[confl as usize]
            .lits
            .iter()
            .map(|l| self.level[l.var().index()])
            .max()
            .unwrap_or(0) as usize;
        if ml == 0 {
            return false;
        }
        if ml < self.decision_level() {
            self.cancel_until(theory, ml);
        }
        let (learnt, bt, lbd) = self.analyze(theory, confl);
        self.cancel_until(theory, bt);
        self.log_add(&learnt);
        self.stats.learnt_clauses += 1;
        self.stats.learnt_literals += learnt.len() as u64;
        if learnt.len() == 1 {
            self.enqueue(learnt[0], NO_REASON);
        } else {
            let first = learnt[0];
            let cref = self.alloc(learnt, true, lbd);
            self.attach(cref);
            self.bump_clause(cref);
            self.enqueue(first, cref);
        }
        self.var_inc /= self.config.var_decay;
        self.cla_inc /= self.config.clause_decay as f32;
        let x = lbd as f64;
        self.ema_fast += (x - self.ema_fast) / 32.0;
        self.ema_slow += (x - self.ema_slow) / 4096.0f64.min(self.stats.conflicts as f64);
        true
    }

    /// Installs a theory conflict clause (all literals false) and returns
    /// a clause reference to analyze.
    fn theory_conflict<T: Theory>(&mut self, theory: &mut T, mut lits: Vec<Lit>) -> Outcome {
        self.stats.theory_conflicts += 1;
        lits.sort();
        lits.dedup();
        debug_assert!(lits.iter().all(|&l| self.lit_value(l) == LBool::False));
        if lits.is_empty() {
            return Outcome::Unsat;
        }
        let ml = lits
            .iter()
            .map(|l| self.level[l.var().index()])
            .max()
            .unwrap() as usize;
        if ml == 0 {
            return Outcome::Unsat;
        }
        if ml < self.decision_level() {
            self.cancel_until(theory, ml);
        }
        if lits.len() == 1 {
            // A unit clause that is false: it holds at level zero.
            self.cancel_until(theory, 0);
            self.enqueue(lits[0], NO_REASON);
            return Outcome::Ok;
        }
        lits.sort_by_key(|x| std::cmp::Reverse(self.level[x.var().index()]));
        let lbd = self.compute_lbd(&lits);
        let cref = self.alloc(lits, true, lbd);
        self.attach(cref);
        Outcome::Conflict(cref)
    }

    /// Adds a clause in the middle of search, restoring the watch invariants.
    fn add_lemma<T: Theory>(
        &mut self,
        theory: &mut T,
        mut lits: Vec<Lit>,
        permanent: bool,
    ) -> Outcome {
        self.stats.theory_lemmas += 1;
        lits.sort();
        lits.dedup();
        for w in lits.windows(2) {
            if w[0] == !w[1] {
                return Outcome::Ok;
            }
        }
        if lits.is_empty() {
            return Outcome::Unsat;
        }
        if lits.len() == 1 {
            self.cancel_until(theory, 0);
            return match self.lit_value(lits[0]) {
                LBool::True => Outcome::Ok,
                LBool::False => Outcome::Unsat,
                LBool::Undef => {
                    self.enqueue(lits[0], NO_REASON);
                    Outcome::Ok
                }
            };
        }
        // Order: non-false literals first, then false ones by decreasing level.
        let key = |s: &Solver, l: &Lit| -> (u8, i64) {
            match s.lit_value(*l) {
                LBool::True => (0, -(s.level[l.var().index()] as i64)),
                LBool::Undef => (0, 0),
                LBool::False => (1, -(s.level[l.var().index()] as i64)),
            }
        };
        lits.sort_by_key(|l| key(self, l));
        let v0 = self.lit_value(lits[0]);
        let v1 = self.lit_value(lits[1]);
        if v0 == LBool::False {
            return self.theory_conflict(theory, lits);
        }
        let cref = self.alloc(lits, !permanent, 0);
        if !permanent {
            let lbd = self.clauses[cref as usize].lits.len() as u32;
            self.clauses[cref as usize].lbd = lbd;
        }
        self.attach(cref);
        if v1 == LBool::False {
            let l0 = self.clauses[cref as usize].lits[0];
            let l1 = self.clauses[cref as usize].lits[1];
            let lvl1 = self.level[l1.var().index()] as usize;
            let needs_unit = v0 == LBool::Undef
                || (v0 == LBool::True && self.level[l0.var().index()] as usize > lvl1);
            if needs_unit {
                self.cancel_until(theory, lvl1);
                if self.lit_value(l0) == LBool::Undef {
                    self.enqueue(l0, cref);
                }
            }
        }
        Outcome::Ok
    }

    fn process_ctx<T: Theory>(
        &mut self,
        theory: &mut T,
        conflict: Option<Vec<Lit>>,
        props: &[Lit],
        lemmas: Vec<(Vec<Lit>, bool)>,
        new_vars: usize,
        phases: Vec<(Var, bool)>,
    ) -> Outcome {
        for _ in 0..new_vars {
            self.new_var();
        }
        for (v, p) in phases {
            self.polarity[v.index()] = p;
        }
        self.deferred.extend(lemmas);
        if let Some(c) = conflict {
            return self.theory_conflict(theory, c);
        }
        for &p in props {
            match self.lit_value(p) {
                LBool::True => {}
                LBool::Undef => {
                    self.stats.theory_propagations += 1;
                    self.enqueue(p, THEORY_REASON);
                }
                LBool::False => {
                    let mut expl = Vec::new();
                    theory.explain(p, &mut expl);
                    let mut clause = vec![p];
                    clause.extend(expl.iter().map(|&e| !e));
                    return self.theory_conflict(theory, clause);
                }
            }
        }
        self.flush_deferred(theory)
    }

    fn flush_deferred<T: Theory>(&mut self, theory: &mut T) -> Outcome {
        while let Some((lemma, permanent)) = self.deferred.pop() {
            match self.add_lemma(theory, lemma, permanent) {
                Outcome::Ok => {}
                other => return other,
            }
        }
        Outcome::Ok
    }

    /// Boolean and theory propagation to a fixpoint.
    fn propagate_all<T: Theory>(&mut self, theory: &mut T) -> Outcome {
        loop {
            if !self.deferred.is_empty() {
                match self.flush_deferred(theory) {
                    Outcome::Ok => {}
                    other => return other,
                }
            }
            if let Some(c) = self.propagate() {
                return Outcome::Conflict(c);
            }
            if self.theory_head >= self.trail.len() {
                return Outcome::Ok;
            }
            if !theory.wants_assignments() {
                self.theory_head = self.trail.len();
                return Outcome::Ok;
            }
            let start = self.theory_head;
            self.theory_head = self.trail.len();
            let scratch = std::mem::take(&mut self.scratch);
            let (conflict, props, lemmas, new_vars, phases) = {
                let mut ctx = TheoryCtx::new(&self.assigns, scratch);
                ctx.props.clear();
                theory.assert_lits(&self.trail[start..], &mut ctx);
                (
                    ctx.conflict,
                    ctx.props,
                    ctx.lemmas,
                    ctx.new_vars,
                    ctx.phases,
                )
            };
            let out = self.process_ctx(theory, conflict, &props, lemmas, new_vars, phases);
            self.scratch = props;
            match out {
                Outcome::Ok => {}
                other => return other,
            }
        }
    }

    fn should_restart(&self) -> bool {
        match self.config.restart {
            RestartPolicy::Glucose => {
                self.conflicts_since_restart >= 50 && self.ema_fast > 1.15 * self.ema_slow
            }
            RestartPolicy::Luby => {
                self.conflicts_since_restart >= luby(self.luby_index) * self.config.luby_unit
            }
        }
    }

    fn search<T: Theory>(&mut self, theory: &mut T) -> LBool {
        loop {
            match self.propagate_all(theory) {
                Outcome::Unsat => return LBool::False,
                Outcome::Conflict(c) => {
                    if !self.learn_from(theory, c) {
                        return LBool::False;
                    }
                    if self.stats.conflicts % 256 == 0 && self.timed_out() {
                        return LBool::Undef;
                    }
                    continue;
                }
                Outcome::Ok => {}
            }
            if self.should_restart() {
                self.stats.restarts += 1;
                self.conflicts_since_restart = 0;
                self.luby_index += 1;
                self.cancel_until(theory, 0);
                if self.timed_out() {
                    return LBool::Undef;
                }
                continue;
            }
            if self.stats.conflicts >= self.next_reduce {
                self.reduce_count += 1;
                self.next_reduce = self.stats.conflicts
                    + self.config.reduce_first
                    + self.config.reduce_inc * self.reduce_count;
                self.reduce_db();
            }
            let mut next = None;
            while self.decision_level() < self.assumptions.len() {
                let p = self.assumptions[self.decision_level()];
                match self.lit_value(p) {
                    LBool::True => self.new_decision_level(theory),
                    LBool::False => {
                        self.analyze_final(theory, !p);
                        return LBool::False;
                    }
                    LBool::Undef => {
                        next = Some(p);
                        break;
                    }
                }
            }
            if next.is_none() {
                next = self.pick_branch();
            }
            match next {
                Some(l) => {
                    self.stats.decisions += 1;
                    if self.stats.decisions % 4096 == 0 && self.timed_out() {
                        return LBool::Undef;
                    }
                    self.new_decision_level(theory);
                    self.enqueue(l, NO_REASON);
                }
                None => {
                    self.stats.final_checks += 1;
                    let scratch = std::mem::take(&mut self.scratch);
                    let (conflict, props, lemmas, new_vars, phases) = {
                        let mut ctx = TheoryCtx::new(&self.assigns, scratch);
                        ctx.props.clear();
                        theory.final_check(&mut ctx);
                        (
                            ctx.conflict,
                            ctx.props,
                            ctx.lemmas,
                            ctx.new_vars,
                            ctx.phases,
                        )
                    };
                    let done = conflict.is_none()
                        && props.is_empty()
                        && lemmas.is_empty()
                        && new_vars == 0;
                    let out = self.process_ctx(theory, conflict, &props, lemmas, new_vars, phases);
                    self.scratch = props;
                    match out {
                        Outcome::Unsat => return LBool::False,
                        Outcome::Conflict(c) => {
                            if !self.learn_from(theory, c) {
                                return LBool::False;
                            }
                        }
                        Outcome::Ok => {
                            if done {
                                return LBool::True;
                            }
                            if self.timed_out() {
                                return LBool::Undef;
                            }
                        }
                    }
                }
            }
        }
    }

    /// Solves the clause set under `assumptions` without a theory. The
    /// solver is left at decision level zero afterwards.
    pub fn solve(&mut self, assumptions: &[Lit]) -> SolveResult {
        let r = self.solve_with(&mut NoTheory, assumptions);
        self.cancel_until(&mut NoTheory, 0);
        r
    }

    /// Solves with a theory. On `Sat` the final assignment stays in place
    /// so the theory can build its model; call [`Solver::reset`] before
    /// adding clauses.
    pub fn solve_with<T: Theory>(&mut self, theory: &mut T, assumptions: &[Lit]) -> SolveResult {
        self.model.clear();
        self.core.clear();
        if !self.ok {
            return SolveResult::Unsat;
        }
        self.cancel_until(theory, 0);
        self.ensure_vars(
            assumptions
                .iter()
                .map(|l| l.var().index() + 1)
                .max()
                .unwrap_or(0),
        );
        self.assumptions = assumptions.to_vec();
        let status = loop {
            let s = self.search(theory);
            if s != LBool::Undef {
                break s;
            }
            if self.timed_out() {
                break LBool::Undef;
            }
        };
        match status {
            LBool::True => {
                self.model = self.assigns.clone();
                SolveResult::Sat
            }
            LBool::False => {
                if self.core.is_empty() {
                    self.ok = false;
                    self.log_add(&[]);
                }
                if let Some(p) = self.proof.as_mut() {
                    let _ = p.flush();
                }
                SolveResult::Unsat
            }
            LBool::Undef => {
                self.cancel_until(theory, 0);
                SolveResult::Unknown
            }
        }
    }

    /// Backtracks to level zero, informing the theory.
    pub fn reset<T: Theory>(&mut self, theory: &mut T) {
        self.cancel_until(theory, 0);
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn lits(xs: &[i64]) -> Vec<Lit> {
        xs.iter().map(|&x| Lit::from_dimacs(x)).collect()
    }

    #[test]
    fn luby_sequence() {
        let s: Vec<u64> = (0..15).map(luby).collect();
        assert_eq!(s, vec![1, 1, 2, 1, 1, 2, 4, 1, 1, 2, 1, 1, 2, 4, 8]);
    }

    #[test]
    fn small_sat_and_unsat() {
        let mut s = Solver::new();
        s.add_clause(&lits(&[1, 2]));
        s.add_clause(&lits(&[-1, 2]));
        s.add_clause(&lits(&[1, -2]));
        assert_eq!(s.solve(&[]), SolveResult::Sat);
        assert!(s.model_lit(Lit::from_dimacs(1)));
        assert!(s.model_lit(Lit::from_dimacs(2)));
        s.add_clause(&lits(&[-1, -2]));
        assert_eq!(s.solve(&[]), SolveResult::Unsat);
    }

    #[test]
    fn assumptions_and_core() {
        let mut s = Solver::new();
        // a -> b, b -> c
        s.add_clause(&lits(&[-1, 2]));
        s.add_clause(&lits(&[-2, 3]));
        s.ensure_vars(5);
        let a = Lit::from_dimacs(1);
        let not_c = Lit::from_dimacs(-3);
        let d = Lit::from_dimacs(4);
        assert_eq!(s.solve(&[d, a, not_c]), SolveResult::Unsat);
        let core = s.unsat_core().to_vec();
        assert!(core.contains(&a));
        assert!(core.contains(&not_c));
        assert!(!core.contains(&d));
        assert_eq!(s.solve(&[a]), SolveResult::Sat);
        assert_eq!(s.solve(&[not_c]), SolveResult::Sat);
        assert!(s.is_ok());
    }

    #[test]
    fn empty_clause_is_unsat() {
        let mut s = Solver::new();
        assert!(!s.add_clause(&[]));
        assert_eq!(s.solve(&[]), SolveResult::Unsat);
    }
}
