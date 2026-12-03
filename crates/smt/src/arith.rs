//! Linear arithmetic: the general simplex method of Dutertre and de Moura
//! ("A fast linear-arithmetic solver for DPLL(T)"), with exact rationals.
//!
//! Every linear term that appears in an atom gets a slack variable
//! defined by a tableau row. Atoms are bounds `x <= c` or `x >= c` on a
//! single variable. Strict bounds use the symbolic infinitesimal delta
//! (values are pairs `c + k*delta`). The tableau is never undone on
//! backtracking; only bounds are, so the current assignment stays valid.
//!
//! Integer reasoning (LIA) uses branch and bound plus Gomory mixed
//! integer cuts derived from tableau rows (see [`Arith::int_check`]).

use sorrel_num::{Int, Rational};
use sorrel_sat::Lit;
use std::cmp::Ordering;
use std::collections::HashMap;
use std::ops::{Add, Sub};

/// A value `c + k*delta` where delta is a positive infinitesimal.
#[derive(Clone, PartialEq, Eq, PartialOrd, Ord, Hash, Debug, Default)]
pub struct DeltaRat {
    pub c: Rational,
    pub k: Rational,
}

impl DeltaRat {
    pub fn new(c: Rational, k: Rational) -> DeltaRat {
        DeltaRat { c, k }
    }

    pub fn from_rat(c: Rational) -> DeltaRat {
        DeltaRat {
            c,
            k: Rational::zero(),
        }
    }

    pub fn scale(&self, a: &Rational) -> DeltaRat {
        DeltaRat {
            c: &self.c * a,
            k: &self.k * a,
        }
    }

    pub fn div(&self, a: &Rational) -> DeltaRat {
        DeltaRat {
            c: &self.c / a,
            k: &self.k / a,
        }
    }

    pub fn is_integral(&self) -> bool {
        self.k.is_zero() && self.c.is_integer()
    }

    /// Largest integer not above this value.
    pub fn floor(&self) -> Int {
        if self.c.is_integer() && self.k.is_negative() {
            self.c.numer() - &Int::one()
        } else {
            self.c.floor()
        }
    }

    /// Concrete value for a given positive delta.
    pub fn concrete(&self, delta: &Rational) -> Rational {
        &self.c + &(&self.k * delta)
    }
}

impl Add<&DeltaRat> for &DeltaRat {
    type Output = DeltaRat;
    fn add(self, o: &DeltaRat) -> DeltaRat {
        DeltaRat {
            c: &self.c + &o.c,
            k: &self.k + &o.k,
        }
    }
}

impl Sub<&DeltaRat> for &DeltaRat {
    type Output = DeltaRat;
    fn sub(self, o: &DeltaRat) -> DeltaRat {
        DeltaRat {
            c: &self.c - &o.c,
            k: &self.k - &o.k,
        }
    }
}

#[derive(Clone, Debug)]
pub struct Bound {
    pub val: DeltaRat,
    pub lit: Lit,
}

#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum AtomKind {
    /// x <= bound
    Le,
    /// x >= bound
    Ge,
}

#[derive(Clone, Debug)]
pub struct Atom {
    pub var: u32,
    pub kind: AtomKind,
    pub bound: Rational,
    /// The literal that is true iff the atom holds.
    pub lit: Lit,
}

struct Row {
    basic: u32,
    /// basic = sum of coeff * var, sorted by var.
    coeffs: Vec<(u32, Rational)>,
}

/// What the integer check asks the caller to do.
pub enum IntAction {
    /// All integer variables have integral values.
    Done,
    /// Split on `var <= bound` (a new atom).
    Branch {
        var: u32,
        bound: Int,
        prefer_low: bool,
    },
    /// Add the lemma `antecedents -> sum(poly) >= bound`, where `poly`
    /// is over original (non-slack) variables.
    Cut {
        poly: Vec<(u32, Rational)>,
        bound: Rational,
        antecedents: Vec<Lit>,
    },
}

#[derive(Default, Clone, Debug)]
pub struct ArithStats {
    pub pivots: u64,
    pub checks: u64,
    pub branches: u64,
    pub cuts: u64,
    pub bound_props: u64,
}

#[derive(Default)]
pub struct Arith {
    vals: Vec<DeltaRat>,
    lower: Vec<Option<Bound>>,
    upper: Vec<Option<Bound>>,
    is_int: Vec<bool>,
    basic_row: Vec<Option<u32>>,
    /// Definition of slack variables over original variables.
    slack_def: Vec<Option<Vec<(u32, Rational)>>>,
    rows: Vec<Row>,
    cols: Vec<Vec<u32>>,
    poly_slack: HashMap<Vec<(u32, Rational)>, u32>,
    pub atoms: Vec<Atom>,
    var_atoms: Vec<Vec<u32>>,
    atom_index: HashMap<(u32, AtomKind, Rational), u32>,
    trail: Vec<(u32, bool, Option<Bound>)>,
    marks: Vec<usize>,
    expl: HashMap<Lit, Vec<Lit>>,
    pub out_props: Vec<Lit>,
    int_calls: u64,
    /// Variables whose bounds changed since the last row propagation.
    touched: Vec<u32>,
    row_stamp: Vec<u64>,
    stamp: u64,
    pub stats: ArithStats,
}

fn find_coeff(row: &[(u32, Rational)], v: u32) -> Option<&Rational> {
    row.binary_search_by_key(&v, |e| e.0)
        .ok()
        .map(|i| &row[i].1)
}

/// Computes `a + c*b` for sorted sparse vectors.
fn axpy(a: &[(u32, Rational)], c: &Rational, b: &[(u32, Rational)]) -> Vec<(u32, Rational)> {
    let mut out = Vec::with_capacity(a.len() + b.len());
    let (mut i, mut j) = (0, 0);
    while i < a.len() || j < b.len() {
        let take_a = j >= b.len() || (i < a.len() && a[i].0 < b[j].0);
        let take_b = i >= a.len() || (j < b.len() && b[j].0 < a[i].0);
        if take_a {
            out.push(a[i].clone());
            i += 1;
        } else if take_b {
            out.push((b[j].0, c * &b[j].1));
            j += 1;
        } else {
            let s = &a[i].1 + &(c * &b[j].1);
            if !s.is_zero() {
                out.push((a[i].0, s));
            }
            i += 1;
            j += 1;
        }
    }
    out
}

impl Arith {
    pub fn new() -> Arith {
        Arith::default()
    }

    pub fn num_vars(&self) -> usize {
        self.vals.len()
    }

    pub fn is_int(&self, v: u32) -> bool {
        self.is_int[v as usize]
    }

    pub fn value(&self, v: u32) -> &DeltaRat {
        &self.vals[v as usize]
    }

    pub fn is_slack(&self, v: u32) -> bool {
        self.slack_def[v as usize].is_some()
    }

    pub fn new_var(&mut self, is_int: bool) -> u32 {
        let v = self.vals.len() as u32;
        self.vals.push(DeltaRat::default());
        self.lower.push(None);
        self.upper.push(None);
        self.is_int.push(is_int);
        self.basic_row.push(None);
        self.slack_def.push(None);
        self.cols.push(Vec::new());
        self.var_atoms.push(Vec::new());
        v
    }

    /// Returns a variable equal to `poly` (sorted, over original
    /// variables, no zero coefficients), creating a slack row if needed.
    pub fn var_for_poly(&mut self, poly: Vec<(u32, Rational)>) -> u32 {
        if poly.len() == 1 && poly[0].1.is_one() {
            return poly[0].0;
        }
        if let Some(&s) = self.poly_slack.get(&poly) {
            return s;
        }
        let is_int = poly
            .iter()
            .all(|(v, c)| self.is_int[*v as usize] && c.is_integer());
        let s = self.new_var(is_int);
        // Express the row over current nonbasic variables.
        let mut row: Vec<(u32, Rational)> = Vec::new();
        let mut val = DeltaRat::default();
        for (v, c) in &poly {
            val = &val + &self.vals[*v as usize].scale(c);
            match self.basic_row[*v as usize] {
                None => row = axpy(&row, &Rational::one(), &[(*v, c.clone())]),
                Some(r) => {
                    let other = self.rows[r as usize].coeffs.clone();
                    row = axpy(&row, c, &other);
                }
            }
        }
        let r = self.rows.len() as u32;
        for (v, _) in &row {
            self.cols[*v as usize].push(r);
        }
        self.rows.push(Row {
            basic: s,
            coeffs: row,
        });
        self.basic_row[s as usize] = Some(r);
        self.vals[s as usize] = val;
        self.slack_def[s as usize] = Some(poly.clone());
        self.poly_slack.insert(poly, s);
        s
    }

    pub fn find_atom(&self, var: u32, kind: AtomKind, bound: &Rational) -> Option<Lit> {
        self.atom_index
            .get(&(var, kind, bound.clone()))
            .map(|&i| self.atoms[i as usize].lit)
    }

    pub fn add_atom(&mut self, var: u32, kind: AtomKind, bound: Rational, lit: Lit) -> u32 {
        let id = self.atoms.len() as u32;
        self.atom_index.insert((var, kind, bound.clone()), id);
        self.atoms.push(Atom {
            var,
            kind,
            bound,
            lit,
        });
        self.var_atoms[var as usize].push(id);
        id
    }

    pub fn push_level(&mut self) {
        self.marks.push(self.trail.len());
    }

    pub fn backtrack(&mut self, level: usize) {
        self.touched.clear();
        if self.marks.len() <= level {
            return;
        }
        let target = self.marks[level];
        self.marks.truncate(level);
        while self.trail.len() > target {
            let (v, is_upper, old) = self.trail.pop().unwrap();
            if is_upper {
                self.upper[v as usize] = old;
            } else {
                self.lower[v as usize] = old;
            }
        }
    }

    /// Asserts an atom with the given polarity. `is_undef` tells whether a
    /// literal is currently unassigned (used to decide what to propagate).
    pub fn assert_atom(
        &mut self,
        id: u32,
        positive: bool,
        is_undef: &dyn Fn(Lit) -> bool,
    ) -> Result<(), Vec<Lit>> {
        let a = self.atoms[id as usize].clone();
        let lit = if positive { a.lit } else { !a.lit };
        let int = self.is_int[a.var as usize];
        let one = Rational::one();
        match (a.kind, positive) {
            (AtomKind::Le, true) => {
                self.assert_upper(a.var, DeltaRat::from_rat(a.bound), lit, is_undef)
            }
            (AtomKind::Ge, true) => {
                self.assert_lower(a.var, DeltaRat::from_rat(a.bound), lit, is_undef)
            }
            (AtomKind::Le, false) => {
                let v = if int {
                    DeltaRat::from_rat(&a.bound + &one)
                } else {
                    DeltaRat::new(a.bound, one)
                };
                self.assert_lower(a.var, v, lit, is_undef)
            }
            (AtomKind::Ge, false) => {
                let v = if int {
                    DeltaRat::from_rat(&a.bound - &one)
                } else {
                    DeltaRat::new(a.bound, -one)
                };
                self.assert_upper(a.var, v, lit, is_undef)
            }
        }
    }

    fn propagate_bounds(&mut self, x: u32, is_undef: &dyn Fn(Lit) -> bool) {
        let lo = self.lower[x as usize].clone();
        let up = self.upper[x as usize].clone();
        for i in 0..self.var_atoms[x as usize].len() {
            let at = &self.atoms[self.var_atoms[x as usize][i] as usize];
            let b = DeltaRat::from_rat(at.bound.clone());
            let mut implied: Option<(Lit, Lit)> = None;
            if let Some(u) = &up {
                match at.kind {
                    AtomKind::Le if u.val <= b => implied = Some((at.lit, u.lit)),
                    AtomKind::Ge if u.val < b => implied = Some((!at.lit, u.lit)),
                    _ => {}
                }
            }
            if implied.is_none() {
                if let Some(l) = &lo {
                    match at.kind {
                        AtomKind::Ge if l.val >= b => implied = Some((at.lit, l.lit)),
                        AtomKind::Le if l.val > b => implied = Some((!at.lit, l.lit)),
                        _ => {}
                    }
                }
            }
            if let Some((p, reason)) = implied {
                if is_undef(p) {
                    self.expl.insert(p, vec![reason]);
                    self.out_props.push(p);
                    self.stats.bound_props += 1;
                }
            }
        }
    }

    fn assert_upper(
        &mut self,
        x: u32,
        val: DeltaRat,
        lit: Lit,
        is_undef: &dyn Fn(Lit) -> bool,
    ) -> Result<(), Vec<Lit>> {
        if let Some(u) = &self.upper[x as usize] {
            if u.val <= val {
                return Ok(());
            }
        }
        if let Some(l) = &self.lower[x as usize] {
            if val < l.val {
                return Err(vec![lit, l.lit]);
            }
        }
        self.touched.push(x);
        let old = self.upper[x as usize].replace(Bound {
            val: val.clone(),
            lit,
        });
        self.trail.push((x, true, old));
        if self.basic_row[x as usize].is_none() && self.vals[x as usize] > val {
            self.update(x, val);
        }
        self.propagate_bounds(x, is_undef);
        Ok(())
    }

    fn assert_lower(
        &mut self,
        x: u32,
        val: DeltaRat,
        lit: Lit,
        is_undef: &dyn Fn(Lit) -> bool,
    ) -> Result<(), Vec<Lit>> {
        if let Some(l) = &self.lower[x as usize] {
            if l.val >= val {
                return Ok(());
            }
        }
        if let Some(u) = &self.upper[x as usize] {
            if val > u.val {
                return Err(vec![lit, u.lit]);
            }
        }
        self.touched.push(x);
        let old = self.lower[x as usize].replace(Bound {
            val: val.clone(),
            lit,
        });
        self.trail.push((x, false, old));
        if self.basic_row[x as usize].is_none() && self.vals[x as usize] < val {
            self.update(x, val);
        }
        self.propagate_bounds(x, is_undef);
        Ok(())
    }

    /// Removes duplicate and stale entries from a column list.
    fn clean_col(&mut self, x: u32) {
        let mut c = std::mem::take(&mut self.cols[x as usize]);
        c.sort_unstable();
        c.dedup();
        c.retain(|&k| find_coeff(&self.rows[k as usize].coeffs, x).is_some());
        self.cols[x as usize] = c;
    }

    fn update(&mut self, x: u32, val: DeltaRat) {
        self.clean_col(x);
        let delta = &val - &self.vals[x as usize];
        for i in 0..self.cols[x as usize].len() {
            let r = self.cols[x as usize][i];
            let row = &self.rows[r as usize];
            if let Some(c) = find_coeff(&row.coeffs, x) {
                let b = row.basic;
                let inc = delta.scale(c);
                self.vals[b as usize] = &self.vals[b as usize] + &inc;
            }
        }
        self.vals[x as usize] = val;
    }

    fn below_lower(&self, x: u32) -> bool {
        matches!(&self.lower[x as usize], Some(l) if self.vals[x as usize] < l.val)
    }

    fn above_upper(&self, x: u32) -> bool {
        matches!(&self.upper[x as usize], Some(u) if self.vals[x as usize] > u.val)
    }

    fn can_increase(&self, x: u32) -> bool {
        match &self.upper[x as usize] {
            None => true,
            Some(u) => self.vals[x as usize] < u.val,
        }
    }

    fn can_decrease(&self, x: u32) -> bool {
        match &self.lower[x as usize] {
            None => true,
            Some(l) => self.vals[x as usize] > l.val,
        }
    }

    /// Runs simplex until all bounds hold or a conflict is found. A
    /// conflict is returned as the bound literals that cannot hold together.
    pub fn check(&mut self) -> Result<(), Vec<Lit>> {
        self.stats.checks += 1;
        loop {
            let mut best: Option<(u32, u32, bool)> = None;
            for (r, row) in self.rows.iter().enumerate() {
                let b = row.basic;
                if best.is_some_and(|(bv, _, _)| bv < b) {
                    continue;
                }
                if self.below_lower(b) {
                    best = Some((b, r as u32, true));
                } else if self.above_upper(b) {
                    best = Some((b, r as u32, false));
                }
            }
            let Some((xi, r, below)) = best else {
                return Ok(());
            };
            let mut pick: Option<u32> = None;
            for (xj, a) in &self.rows[r as usize].coeffs {
                let ok = if below == a.is_positive() {
                    self.can_increase(*xj)
                } else {
                    self.can_decrease(*xj)
                };
                if ok && pick.is_none_or(|p| *xj < p) {
                    pick = Some(*xj);
                }
            }
            match pick {
                None => {
                    let mut expl = Vec::new();
                    let bound = if below {
                        self.lower[xi as usize].as_ref()
                    } else {
                        self.upper[xi as usize].as_ref()
                    };
                    expl.push(bound.unwrap().lit);
                    for (xj, a) in &self.rows[r as usize].coeffs {
                        let use_upper = below == a.is_positive();
                        let b = if use_upper {
                            &self.upper[*xj as usize]
                        } else {
                            &self.lower[*xj as usize]
                        };
                        expl.push(b.as_ref().unwrap().lit);
                    }
                    return Err(expl);
                }
                Some(xj) => {
                    let target = if below {
                        self.lower[xi as usize].as_ref().unwrap().val.clone()
                    } else {
                        self.upper[xi as usize].as_ref().unwrap().val.clone()
                    };
                    self.pivot_and_update(r, xi, xj, target);
                }
            }
        }
    }

    fn pivot_and_update(&mut self, r: u32, xi: u32, xj: u32, v: DeltaRat) {
        self.stats.pivots += 1;
        let a = find_coeff(&self.rows[r as usize].coeffs, xj)
            .unwrap()
            .clone();
        let theta = (&v - &self.vals[xi as usize]).div(&a);
        self.vals[xi as usize] = v;
        self.vals[xj as usize] = &self.vals[xj as usize] + &theta;
        self.clean_col(xj);
        for i in 0..self.cols[xj as usize].len() {
            let k = self.cols[xj as usize][i];
            if k == r {
                continue;
            }
            if let Some(c) = find_coeff(&self.rows[k as usize].coeffs, xj) {
                let b = self.rows[k as usize].basic;
                let inc = theta.scale(c);
                self.vals[b as usize] = &self.vals[b as usize] + &inc;
            }
        }
        self.pivot(r, xi, xj, a);
    }

    fn pivot(&mut self, r: u32, xi: u32, xj: u32, a: Rational) {
        // xi = a*xj + rest  =>  xj = (1/a) xi - (1/a) rest
        let inv = a.recip();
        let neg_inv = -&inv;
        let old = std::mem::take(&mut self.rows[r as usize].coeffs);
        let mut new_row: Vec<(u32, Rational)> = Vec::with_capacity(old.len());
        for (v, c) in old {
            if v == xj {
                continue;
            }
            new_row.push((v, &c * &neg_inv));
        }
        let pos = new_row.binary_search_by_key(&xi, |e| e.0).unwrap_err();
        new_row.insert(pos, (xi, inv));
        self.rows[r as usize].coeffs = new_row;
        self.rows[r as usize].basic = xj;
        self.basic_row[xi as usize] = None;
        self.basic_row[xj as usize] = Some(r);
        self.cols[xi as usize].push(r);
        let col = std::mem::take(&mut self.cols[xj as usize]);
        for k in col {
            if k == r {
                continue;
            }
            let Some(c) = find_coeff(&self.rows[k as usize].coeffs, xj).cloned() else {
                continue;
            };
            let base: Vec<(u32, Rational)> = self.rows[k as usize]
                .coeffs
                .iter()
                .filter(|e| e.0 != xj)
                .cloned()
                .collect();
            let merged = axpy(&base, &c, &self.rows[r as usize].coeffs);
            for (v, _) in &merged {
                if find_coeff(&base, *v).is_none() {
                    self.cols[*v as usize].push(k);
                }
            }
            self.rows[k as usize].coeffs = merged;
        }
    }

    /// Bound propagation over tableau rows: for every short row that
    /// contains a variable whose bound changed, derive implied bounds for
    /// each variable of the row from the bounds of the others and
    /// propagate the atoms they imply.
    pub fn propagate_rows(&mut self, is_undef: &dyn Fn(Lit) -> bool) {
        let touched = std::mem::take(&mut self.touched);
        self.stamp += 1;
        if self.row_stamp.len() < self.rows.len() {
            self.row_stamp.resize(self.rows.len(), 0);
        }
        let mut rows = Vec::new();
        for x in touched {
            let mut cand: Vec<u32> = self.cols[x as usize].clone();
            if let Some(r) = self.basic_row[x as usize] {
                cand.push(r);
            }
            for r in cand {
                if self.row_stamp[r as usize] != self.stamp {
                    self.row_stamp[r as usize] = self.stamp;
                    rows.push(r);
                }
            }
            if rows.len() > 64 {
                break;
            }
        }
        for r in rows {
            self.propagate_row(r, is_undef);
        }
    }

    fn propagate_row(&mut self, r: u32, is_undef: &dyn Fn(Lit) -> bool) {
        let row = &self.rows[r as usize];
        if row.coeffs.len() > 10 {
            return;
        }
        // sum of c_j * x_j = 0 over all entries (the basic one has c = -1).
        let mut ents: Vec<(u32, Rational)> = row.coeffs.clone();
        ents.push((row.basic, -Rational::one()));
        for k in 0..ents.len() {
            let (xk, ref ck) = ents[k];
            if self.var_atoms[xk as usize].is_empty() {
                continue;
            }
            for want_upper in [true, false] {
                let mut sum = DeltaRat::default();
                let mut lits = Vec::new();
                let mut ok = true;
                for (j, (xj, cj)) in ents.iter().enumerate() {
                    if j == k {
                        continue;
                    }
                    let coef = -(cj / ck);
                    let b = if coef.is_positive() == want_upper {
                        &self.upper[*xj as usize]
                    } else {
                        &self.lower[*xj as usize]
                    };
                    match b {
                        Some(b) => {
                            sum = &sum + &b.val.scale(&coef);
                            lits.push(b.lit);
                        }
                        None => {
                            ok = false;
                            break;
                        }
                    }
                }
                if !ok {
                    continue;
                }
                for i in 0..self.var_atoms[xk as usize].len() {
                    let at = &self.atoms[self.var_atoms[xk as usize][i] as usize];
                    let b = DeltaRat::from_rat(at.bound.clone());
                    let p = match (want_upper, at.kind) {
                        (true, AtomKind::Le) if sum <= b => at.lit,
                        (true, AtomKind::Ge) if sum < b => !at.lit,
                        (false, AtomKind::Ge) if sum >= b => at.lit,
                        (false, AtomKind::Le) if sum > b => !at.lit,
                        _ => continue,
                    };
                    if is_undef(p) {
                        self.expl.insert(p, lits.clone());
                        self.out_props.push(p);
                        self.stats.bound_props += 1;
                    }
                }
            }
        }
    }

    pub fn explain(&self, lit: Lit, out: &mut Vec<Lit>) -> bool {
        match self.expl.get(&lit) {
            Some(e) => {
                out.extend_from_slice(e);
                true
            }
            None => false,
        }
    }

    /// Integer feasibility step, called on a complete assignment after
    /// [`Arith::check`] succeeded. `int_vars` are the original integer
    /// variables to examine.
    ///
    /// Branch and bound is the default. Every third call that finds a
    /// fractional variable first tries a Gomory mixed integer cut from the
    /// variable's tableau row, which applies when every nonbasic variable
    /// in that row sits at one of its bounds.
    pub fn int_check(&mut self, int_vars: &[u32]) -> IntAction {
        let mut frac = None;
        for &v in int_vars {
            if !self.vals[v as usize].is_integral() {
                frac = Some(v);
                break;
            }
        }
        // Integral original variables imply integral integer slacks, but a
        // basic integer slack row can still help produce a cut.
        let Some(x) = frac else {
            return IntAction::Done;
        };
        self.int_calls += 1;
        if self.int_calls % 3 == 0 && self.stats.cuts < 2000 {
            if let Some(cut) = self.gomory_cut(x) {
                self.stats.cuts += 1;
                return cut;
            }
        }
        self.stats.branches += 1;
        let v = &self.vals[x as usize];
        let floor = v.floor();
        let prefer_low =
            (&v.c - &Rational::from_int(floor.clone())) <= Rational::new(Int::one(), Int::from(2));
        IntAction::Branch {
            var: x,
            bound: floor,
            prefer_low,
        }
    }

    fn gomory_cut(&self, xi: u32) -> Option<IntAction> {
        let r = self.basic_row[xi as usize]?;
        let beta = &self.vals[xi as usize];
        if !beta.k.is_zero() {
            return None;
        }
        let f0 = beta.c.fract();
        if f0.is_zero() {
            return None;
        }
        let one = Rational::one();
        let one_minus_f0 = &one - &f0;
        // Cut: sum g_j * y_j >= 1 with y_j = x_j - l_j or u_j - x_j.
        let mut cut: Vec<(u32, Rational)> = Vec::new();
        let mut rhs = one.clone();
        let mut ants = Vec::new();
        for (xj, a) in &self.rows[r as usize].coeffs {
            let val = &self.vals[*xj as usize];
            let at_lower = matches!(&self.lower[*xj as usize], Some(l) if l.val == *val);
            let at_upper = matches!(&self.upper[*xj as usize], Some(u) if u.val == *val);
            if !val.k.is_zero() {
                return None;
            }
            // x_i = beta + sum c_j y_j  with c_j = a (lower) or -a (upper)
            let (c, bound) = if at_lower {
                (a.clone(), self.lower[*xj as usize].as_ref().unwrap())
            } else if at_upper {
                (-a, self.upper[*xj as usize].as_ref().unwrap())
            } else {
                return None;
            };
            // Row in the form x_i - sum c_j y_j = beta: abar_j = -c_j.
            let abar = -&c;
            let int_j = self.is_int[*xj as usize] && bound.val.c.is_integer();
            let g = if int_j {
                let fj = abar.fract();
                if fj <= f0 {
                    &fj / &f0
                } else {
                    &(&one - &fj) / &one_minus_f0
                }
            } else if abar.is_positive() {
                &abar / &f0
            } else {
                &(-&abar) / &one_minus_f0
            };
            if g.is_zero() {
                continue;
            }
            ants.push(bound.lit);
            // g*y_j: lower -> g*x_j - g*l_j ; upper -> -g*x_j + g*u_j
            let (coef, shift) = if at_lower {
                (g.clone(), -(&g * &bound.val.c))
            } else {
                (-&g, &g * &bound.val.c)
            };
            rhs = &rhs - &shift;
            cut = axpy(&cut, &Rational::one(), &[(*xj, coef)]);
        }
        if cut.is_empty() {
            return None;
        }
        // Expand slack variables into original variables.
        let mut poly: Vec<(u32, Rational)> = Vec::new();
        for (v, c) in &cut {
            match &self.slack_def[*v as usize] {
                Some(def) => poly = axpy(&poly, c, def),
                None => poly = axpy(&poly, &Rational::one(), &[(*v, c.clone())]),
            }
        }
        if poly.is_empty() {
            return None;
        }
        // Keep the coefficients from growing without bound.
        if poly
            .iter()
            .any(|(_, c)| c.numer().bit_len() > 64 || c.denom().bit_len() > 64)
        {
            return None;
        }
        Some(IntAction::Cut {
            poly,
            bound: rhs,
            antecedents: ants,
        })
    }

    /// A positive rational delta such that replacing the infinitesimal by
    /// it keeps every bound satisfied.
    pub fn compute_delta(&self) -> Rational {
        let mut delta = Rational::one();
        for v in 0..self.vals.len() {
            let x = &self.vals[v];
            if let Some(l) = &self.lower[v] {
                if l.val.c < x.c && l.val.k > x.k {
                    let d = &(&x.c - &l.val.c) / &(&l.val.k - &x.k);
                    if d < delta {
                        delta = d;
                    }
                }
            }
            if let Some(u) = &self.upper[v] {
                if x.c < u.val.c && x.k > u.val.k {
                    let d = &(&u.val.c - &x.c) / &(&x.k - &u.val.k);
                    if d < delta {
                        delta = d;
                    }
                }
            }
        }
        delta
    }

    /// Debug helper: checks that every row equation holds.
    pub fn rows_consistent(&self) -> bool {
        self.rows.iter().all(|row| {
            let mut s = DeltaRat::default();
            for (v, c) in &row.coeffs {
                s = &s + &self.vals[*v as usize].scale(c);
            }
            s.cmp(&self.vals[row.basic as usize]) == Ordering::Equal
        })
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use sorrel_sat::Var;

    fn r(x: i64) -> Rational {
        Rational::from_i64(x)
    }

    fn undef(_: Lit) -> bool {
        true
    }

    #[test]
    fn simple_feasible_and_infeasible() {
        // x + y <= 4, x - y >= 2, y >= 3  -> infeasible (x >= 5, x <= 1)
        let mut a = Arith::new();
        let x = a.new_var(false);
        let y = a.new_var(false);
        let s1 = a.var_for_poly(vec![(x, r(1)), (y, r(1))]);
        let s2 = a.var_for_poly(vec![(x, r(1)), (y, r(-1))]);
        let l1 = Var(1).positive();
        let l2 = Var(2).positive();
        let l3 = Var(3).positive();
        let a1 = a.add_atom(s1, AtomKind::Le, r(4), l1);
        let a2 = a.add_atom(s2, AtomKind::Ge, r(2), l2);
        let a3 = a.add_atom(y, AtomKind::Ge, r(3), l3);
        a.push_level();
        a.assert_atom(a1, true, &undef).unwrap();
        a.assert_atom(a2, true, &undef).unwrap();
        assert!(a.check().is_ok());
        assert!(a.rows_consistent());
        a.push_level();
        a.assert_atom(a3, true, &undef).unwrap();
        let mut c = a.check().unwrap_err();
        c.sort();
        assert_eq!(c, vec![l1, l2, l3]);
        a.backtrack(1);
        assert!(a.check().is_ok());
        assert!(a.rows_consistent());
    }

    #[test]
    fn strict_bounds_use_delta() {
        // x > 0, x < 1 : feasible with x = delta-ish
        let mut a = Arith::new();
        let x = a.new_var(false);
        let le0 = a.add_atom(x, AtomKind::Le, r(0), Var(1).positive());
        let ge1 = a.add_atom(x, AtomKind::Ge, r(1), Var(2).positive());
        a.push_level();
        a.assert_atom(le0, false, &undef).unwrap();
        a.assert_atom(ge1, false, &undef).unwrap();
        assert!(a.check().is_ok());
        let d = a.compute_delta();
        let v = a.value(x).concrete(&d);
        assert!(v > r(0) && v < r(1));
    }

    #[test]
    fn bound_propagation() {
        let mut a = Arith::new();
        let x = a.new_var(false);
        let le3 = a.add_atom(x, AtomKind::Le, r(3), Var(1).positive());
        let _le5 = a.add_atom(x, AtomKind::Le, r(5), Var(2).positive());
        let _ge4 = a.add_atom(x, AtomKind::Ge, r(4), Var(3).positive());
        a.push_level();
        a.assert_atom(le3, true, &undef).unwrap();
        assert!(a.out_props.contains(&Var(2).positive()));
        assert!(a.out_props.contains(&Var(3).negative()));
    }

    #[test]
    fn integer_branching_needed() {
        // 2x = 1 over integers: relaxation x = 1/2 is fractional.
        let mut a = Arith::new();
        let x = a.new_var(true);
        let s = a.var_for_poly(vec![(x, r(2))]);
        let le = a.add_atom(s, AtomKind::Le, r(1), Var(1).positive());
        let ge = a.add_atom(s, AtomKind::Ge, r(1), Var(2).positive());
        a.push_level();
        a.assert_atom(le, true, &undef).unwrap();
        a.assert_atom(ge, true, &undef).unwrap();
        assert!(a.check().is_ok());
        match a.int_check(&[x]) {
            IntAction::Branch { var, bound, .. } => {
                assert_eq!(var, x);
                assert_eq!(bound, Int::zero());
            }
            _ => panic!("expected a branch"),
        }
    }
}
