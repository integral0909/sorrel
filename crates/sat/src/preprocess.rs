//! Clause-level preprocessing: subsumption, self-subsuming resolution
//! (strengthening) and bounded variable elimination (BVE).
//!
//! The preprocessor works on a plain clause list before the clauses are
//! loaded into the CDCL solver. Every step is logged as DRAT so proofs
//! stay checkable against the original formula. Eliminated clauses are
//! kept on a reconstruction stack to extend models of the simplified
//! formula to models of the original one.

use crate::dimacs::Cnf;
use crate::lit::{Lit, Var};
use std::fmt::Write as _;

#[derive(Clone, Debug, Default)]
pub struct PreprocessStats {
    pub subsumed: usize,
    pub strengthened: usize,
    pub eliminated_vars: usize,
    pub resolvents: usize,
    pub clauses_before: usize,
    pub clauses_after: usize,
}

/// Information needed to turn a model of the simplified formula into a
/// model of the original formula.
#[derive(Clone, Debug, Default)]
pub struct Reconstruction {
    stack: Vec<(Lit, Vec<Lit>)>,
}

impl Reconstruction {
    /// Extends `model` (indexed by variable, true = positive) in place.
    pub fn extend(&self, model: &mut [bool]) {
        for (pivot, clause) in self.stack.iter().rev() {
            let sat = clause
                .iter()
                .any(|l| model[l.var().index()] == l.is_positive());
            if !sat {
                model[pivot.var().index()] = pivot.is_positive();
            }
        }
    }
}

pub struct Preprocessor<'a> {
    clauses: Vec<Vec<Lit>>,
    removed: Vec<bool>,
    occ: Vec<Vec<usize>>,
    frozen: Vec<bool>,
    eliminated: Vec<bool>,
    marks: Vec<u8>,
    recon: Reconstruction,
    proof: Option<&'a mut String>,
    budget: i64,
    pub stats: PreprocessStats,
}

impl<'a> Preprocessor<'a> {
    pub fn new(cnf: &Cnf, frozen: &[Var], proof: Option<&'a mut String>) -> Preprocessor<'a> {
        let n = cnf.num_vars;
        let mut p = Preprocessor {
            clauses: Vec::new(),
            removed: Vec::new(),
            occ: vec![Vec::new(); 2 * n],
            frozen: vec![false; n],
            eliminated: vec![false; n],
            marks: vec![0; 2 * n],
            recon: Reconstruction::default(),
            proof,
            budget: 20_000_000,
            stats: PreprocessStats {
                clauses_before: cnf.clauses.len(),
                ..Default::default()
            },
        };
        for v in frozen {
            if v.index() < n {
                p.frozen[v.index()] = true;
            }
        }
        for c in &cnf.clauses {
            let mut c = c.clone();
            c.sort();
            c.dedup();
            if c.windows(2).any(|w| w[0] == !w[1]) {
                continue;
            }
            p.push_clause(c);
        }
        p
    }

    fn push_clause(&mut self, c: Vec<Lit>) -> usize {
        let id = self.clauses.len();
        for &l in &c {
            self.occ[l.index()].push(id);
        }
        self.clauses.push(c);
        self.removed.push(false);
        id
    }

    fn log(&mut self, del: bool, lits: &[Lit]) {
        if let Some(p) = self.proof.as_mut() {
            if del {
                p.push_str("d ");
            }
            for l in lits {
                let _ = write!(p, "{} ", l.to_dimacs());
            }
            p.push_str("0\n");
        }
    }

    fn remove(&mut self, id: usize) {
        if !self.removed[id] {
            self.removed[id] = true;
            let c = self.clauses[id].clone();
            self.log(true, &c);
        }
    }

    fn active_occ(&self, l: Lit) -> Vec<usize> {
        self.occ[l.index()]
            .iter()
            .copied()
            .filter(|&i| !self.removed[i] && self.clauses[i].contains(&l))
            .collect()
    }

    /// Subsumption and strengthening with the clause `id` as the subsumer.
    fn backward_subsume(&mut self, id: usize) {
        if self.removed[id] {
            return;
        }
        let c = self.clauses[id].clone();
        for &l in &c {
            self.marks[l.index()] = 1;
        }
        // Candidates: clauses containing the least frequent literal of c,
        // or its negation (for strengthening).
        for &l in &c {
            for &cand_lit in &[l, !l] {
                let occs = self.occ[cand_lit.index()].clone();
                for d in occs {
                    if d == id || self.removed[d] || self.clauses[d].len() < c.len() {
                        continue;
                    }
                    self.budget -= self.clauses[d].len() as i64;
                    // Count literals of c found in d, allowing one flipped.
                    let mut found = 0;
                    let mut flipped: Option<Lit> = None;
                    for &x in &self.clauses[d] {
                        if self.marks[x.index()] == 1 {
                            found += 1;
                        } else if self.marks[(!x).index()] == 1 && flipped.is_none() {
                            flipped = Some(x);
                            found += 1;
                        }
                    }
                    if found < c.len() {
                        continue;
                    }
                    match flipped {
                        None => {
                            self.stats.subsumed += 1;
                            self.remove(d);
                        }
                        Some(x) => {
                            // d contains c with one literal negated: drop x.
                            let mut nd: Vec<Lit> = self.clauses[d].clone();
                            nd.retain(|&y| y != x);
                            self.stats.strengthened += 1;
                            self.log(false, &nd);
                            self.remove(d);
                            let nid = self.push_clause(nd);
                            let _ = nid;
                        }
                    }
                }
            }
        }
        for &l in &c {
            self.marks[l.index()] = 0;
        }
    }

    fn subsumption_round(&mut self) {
        let mut order: Vec<usize> = (0..self.clauses.len())
            .filter(|&i| !self.removed[i])
            .collect();
        order.sort_by_key(|&i| self.clauses[i].len());
        for id in order {
            if self.budget < 0 {
                return;
            }
            self.backward_subsume(id);
        }
    }

    fn resolve(&self, a: &[Lit], b: &[Lit], v: Var) -> Option<Vec<Lit>> {
        let mut out: Vec<Lit> = a.iter().copied().filter(|l| l.var() != v).collect();
        for &l in b {
            if l.var() == v {
                continue;
            }
            if out.contains(&!l) {
                return None;
            }
            if !out.contains(&l) {
                out.push(l);
            }
        }
        out.sort();
        Some(out)
    }

    fn try_eliminate(&mut self, v: Var) -> bool {
        let pos = self.active_occ(v.positive());
        let neg = self.active_occ(v.negative());
        if pos.is_empty() && neg.is_empty() {
            return false;
        }
        if pos.len() > 12 && neg.len() > 12 {
            return false;
        }
        let limit = pos.len() + neg.len();
        let mut resolvents = Vec::new();
        for &p in &pos {
            for &n in &neg {
                self.budget -= (self.clauses[p].len() + self.clauses[n].len()) as i64;
                if let Some(r) = self.resolve(&self.clauses[p], &self.clauses[n], v) {
                    if r.len() > 24 {
                        return false;
                    }
                    resolvents.push(r);
                    if resolvents.len() > limit {
                        return false;
                    }
                }
            }
        }
        for r in &resolvents {
            self.log(false, r);
        }
        self.stats.resolvents += resolvents.len();
        let mut new_ids = Vec::new();
        for r in resolvents {
            new_ids.push(self.push_clause(r));
        }
        for &p in &pos {
            self.recon
                .stack
                .push((v.positive(), self.clauses[p].clone()));
            self.remove(p);
        }
        for &n in &neg {
            self.recon
                .stack
                .push((v.negative(), self.clauses[n].clone()));
            self.remove(n);
        }
        self.eliminated[v.index()] = true;
        self.stats.eliminated_vars += 1;
        for id in new_ids {
            self.backward_subsume(id);
        }
        true
    }

    fn elimination_round(&mut self) {
        let n = self.frozen.len();
        let mut order: Vec<usize> = (0..n)
            .filter(|&v| !self.frozen[v] && !self.eliminated[v])
            .collect();
        order.sort_by_key(|&v| self.occ[2 * v].len() * self.occ[2 * v + 1].len());
        for v in order {
            if self.budget < 0 {
                return;
            }
            self.try_eliminate(Var(v as u32));
        }
    }

    /// Runs the preprocessing passes and returns the simplified formula.
    pub fn run(mut self) -> (Cnf, Reconstruction, PreprocessStats) {
        self.subsumption_round();
        self.elimination_round();
        self.subsumption_round();
        let clauses: Vec<Vec<Lit>> = self
            .clauses
            .iter()
            .enumerate()
            .filter(|(i, _)| !self.removed[*i])
            .map(|(_, c)| c.clone())
            .collect();
        self.stats.clauses_after = clauses.len();
        let cnf = Cnf {
            num_vars: self.frozen.len(),
            clauses,
        };
        (cnf, self.recon, self.stats)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::dimacs::parse_dimacs;

    fn eval(cnf: &Cnf, m: &[bool]) -> bool {
        cnf.clauses
            .iter()
            .all(|c| c.iter().any(|l| m[l.var().index()] == l.is_positive()))
    }

    #[test]
    fn subsumption_and_strengthening() {
        let cnf = parse_dimacs("1 2 0\n1 2 3 0\n-1 2 0\n").unwrap();
        let (out, _, st) = Preprocessor::new(&cnf, &[Var(0), Var(1), Var(2)], None).run();
        assert!(st.subsumed + st.strengthened >= 2);
        // (1 2) and (-1 2) strengthen to (2).
        assert!(out.clauses.iter().any(|c| c == &vec![Lit::from_dimacs(2)]));
    }

    #[test]
    fn elimination_preserves_models() {
        let cnf = parse_dimacs("1 2 0\n-1 3 0\n-2 -3 0\n2 3 4 0\n-4 1 0\n").unwrap();
        let (out, rec, st) = Preprocessor::new(&cnf, &[], None).run();
        assert!(st.eliminated_vars > 0);
        // Brute-force: every model of `out` extends to a model of `cnf`.
        for bits in 0..16u32 {
            let mut m: Vec<bool> = (0..4).map(|i| bits >> i & 1 == 1).collect();
            if eval(&out, &m) {
                rec.extend(&mut m);
                assert!(eval(&cnf, &m));
            }
        }
    }
}
