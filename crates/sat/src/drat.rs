//! A DRAT proof checker using backward checking.
//!
//! The checker first replays the proof forward to find the formula in
//! which the empty clause is derived. It then walks the proof backwards.
//! Only lemmas that were used to derive a later checked clause are
//! verified ("core" lemmas), each against the clauses that were active at
//! the point the lemma was added. A lemma is accepted if it has the RUP
//! property (reverse unit propagation) or, failing that, the RAT property
//! on its first literal.

use crate::dimacs::Cnf;
use crate::lit::Lit;
use std::collections::HashMap;
use std::fmt;

#[derive(Clone, Copy)]
enum Step {
    Add(u32),
    Del(u32),
}

#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct DratStats {
    pub lemmas: usize,
    pub deletions: usize,
    pub checked: usize,
    pub rat_checks: usize,
    pub ignored_deletions: usize,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct DratError(pub String);

impl fmt::Display for DratError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{}", self.0)
    }
}

impl std::error::Error for DratError {}

const NONE: u32 = u32::MAX;

struct Checker {
    clauses: Vec<Vec<Lit>>,
    pivot: Vec<Option<Lit>>,
    active: Vec<bool>,
    marked: Vec<bool>,
    watches: Vec<Vec<u32>>,
    units: Vec<u32>,
    has_empty_original: bool,
    value: Vec<i8>,
    reason: Vec<u32>,
    trail: Vec<Lit>,
    seen: Vec<bool>,
}

impl Checker {
    fn lit_value(&self, l: Lit) -> i8 {
        let v = self.value[l.var().index()];
        if l.is_positive() {
            v
        } else {
            -v
        }
    }

    fn ensure_var(&mut self, l: Lit) {
        let n = l.var().index() + 1;
        if self.value.len() < n {
            self.value.resize(n, 0);
            self.reason.resize(n, NONE);
            self.seen.resize(n, false);
            self.watches.resize(2 * n, Vec::new());
        }
    }

    fn add_clause(&mut self, lits: &[Lit]) -> u32 {
        let mut c: Vec<Lit> = Vec::with_capacity(lits.len());
        for &l in lits {
            if !c.contains(&l) {
                c.push(l);
            }
            self.ensure_var(l);
        }
        let id = self.clauses.len() as u32;
        self.pivot.push(c.first().copied());
        if c.len() >= 2 {
            self.watches[c[0].index()].push(id);
            self.watches[c[1].index()].push(id);
        } else if c.len() == 1 {
            self.units.push(id);
        }
        self.clauses.push(c);
        self.active.push(false);
        self.marked.push(false);
        id
    }

    fn assign(&mut self, l: Lit, reason: u32) {
        self.value[l.var().index()] = if l.is_positive() { 1 } else { -1 };
        self.reason[l.var().index()] = reason;
        self.trail.push(l);
    }

    fn reset(&mut self) {
        for &l in &self.trail {
            self.value[l.var().index()] = 0;
            self.reason[l.var().index()] = NONE;
        }
        self.trail.clear();
    }

    fn propagate(&mut self, mut head: usize) -> Option<u32> {
        while head < self.trail.len() {
            let p = self.trail[head];
            head += 1;
            let fl = !p;
            let ws = std::mem::take(&mut self.watches[fl.index()]);
            let mut keep = Vec::with_capacity(ws.len());
            let mut conflict = None;
            let mut i = 0;
            while i < ws.len() {
                let cid = ws[i];
                i += 1;
                if !self.active[cid as usize] {
                    keep.push(cid);
                    continue;
                }
                let c = &mut self.clauses[cid as usize];
                if c[0] == fl {
                    c.swap(0, 1);
                }
                let first = c[0];
                if self.lit_value(first) == 1 {
                    keep.push(cid);
                    continue;
                }
                let mut moved = false;
                for k in 2..self.clauses[cid as usize].len() {
                    let l = self.clauses[cid as usize][k];
                    if self.lit_value(l) != -1 {
                        self.clauses[cid as usize].swap(1, k);
                        self.watches[l.index()].push(cid);
                        moved = true;
                        break;
                    }
                }
                if moved {
                    continue;
                }
                keep.push(cid);
                if self.lit_value(first) == -1 {
                    conflict = Some(cid);
                    keep.extend_from_slice(&ws[i..]);
                    break;
                }
                self.assign(first, cid);
            }
            self.watches[fl.index()] = keep;
            if conflict.is_some() {
                return conflict;
            }
        }
        None
    }

    /// Checks that assigning the negation of `lits` leads to a conflict by
    /// unit propagation over active clauses. On success, marks every clause
    /// used in the conflict.
    fn rup(&mut self, lits: &[Lit]) -> bool {
        self.reset();
        let mut conflict = None;
        for &l in lits {
            self.ensure_var(l);
            match self.lit_value(l) {
                1 => return true, // tautology: l and !l both in clause
                -1 => {}
                _ => self.assign(!l, NONE),
            }
        }
        for i in 0..self.units.len() {
            let cid = self.units[i];
            if !self.active[cid as usize] {
                continue;
            }
            let u = self.clauses[cid as usize][0];
            match self.lit_value(u) {
                1 => {}
                -1 => {
                    conflict = Some(cid);
                    break;
                }
                _ => self.assign(u, cid),
            }
        }
        if conflict.is_none() {
            conflict = self.propagate(0);
        }
        let Some(confl) = conflict else {
            self.reset();
            return false;
        };
        self.mark_conflict(confl);
        self.reset();
        true
    }

    fn mark_conflict(&mut self, confl: u32) {
        self.marked[confl as usize] = true;
        for &l in &self.clauses[confl as usize] {
            self.seen[l.var().index()] = true;
        }
        for i in (0..self.trail.len()).rev() {
            let v = self.trail[i].var().index();
            if !self.seen[v] {
                continue;
            }
            self.seen[v] = false;
            let r = self.reason[v];
            if r != NONE {
                self.marked[r as usize] = true;
                for k in 0..self.clauses[r as usize].len() {
                    let w = self.clauses[r as usize][k].var().index();
                    if w != v {
                        self.seen[w] = true;
                    }
                }
            }
        }
        for &l in &self.trail {
            self.seen[l.var().index()] = false;
        }
        for &l in &self.clauses[confl as usize] {
            self.seen[l.var().index()] = false;
        }
    }

    fn rat(&mut self, cid: u32) -> bool {
        let Some(p) = self.pivot[cid as usize] else {
            return false;
        };
        let lemma = self.clauses[cid as usize].clone();
        let np = !p;
        let candidates: Vec<u32> = (0..self.clauses.len() as u32)
            .filter(|&d| self.active[d as usize] && self.clauses[d as usize].contains(&np))
            .collect();
        for d in candidates {
            let mut res = lemma.clone();
            for &l in &self.clauses[d as usize] {
                if l != np && !res.contains(&l) {
                    res.push(l);
                }
            }
            if !self.rup(&res) {
                return false;
            }
            self.marked[d as usize] = true;
        }
        true
    }
}

fn parse_proof_line(line: &str, lineno: usize) -> Result<(bool, Vec<Lit>), DratError> {
    let mut toks = line.split_whitespace().peekable();
    let mut del = false;
    if toks.peek() == Some(&"d") {
        del = true;
        toks.next();
    }
    let mut lits = Vec::new();
    let mut closed = false;
    for t in toks {
        let x: i64 = t
            .parse()
            .map_err(|_| DratError(format!("proof line {}: bad literal '{}'", lineno, t)))?;
        if x == 0 {
            closed = true;
            break;
        }
        lits.push(Lit::from_dimacs(x));
    }
    if !closed {
        return Err(DratError(format!(
            "proof line {}: clause not terminated by 0",
            lineno
        )));
    }
    Ok((del, lits))
}

/// Checks a textual DRAT proof of unsatisfiability for `cnf`.
pub fn check_drat(cnf: &Cnf, proof: &str) -> Result<DratStats, DratError> {
    if proof.bytes().any(|b| b >= 128) {
        return Err(DratError("binary DRAT proofs are not supported".into()));
    }
    let mut ck = Checker {
        clauses: Vec::new(),
        pivot: Vec::new(),
        active: Vec::new(),
        marked: Vec::new(),
        watches: Vec::new(),
        units: Vec::new(),
        has_empty_original: false,
        value: Vec::new(),
        reason: Vec::new(),
        trail: Vec::new(),
        seen: Vec::new(),
    };
    let mut stats = DratStats::default();
    let mut lookup: HashMap<Vec<Lit>, Vec<u32>> = HashMap::new();
    let key = |lits: &[Lit]| {
        let mut k = lits.to_vec();
        k.sort();
        k.dedup();
        k
    };
    for c in &cnf.clauses {
        if c.is_empty() {
            ck.has_empty_original = true;
        }
        let id = ck.add_clause(c);
        ck.active[id as usize] = true;
        lookup.entry(key(c)).or_default().push(id);
    }
    if ck.has_empty_original {
        return Ok(stats);
    }
    let mut steps = Vec::new();
    let mut found_empty = false;
    for (i, raw) in proof.lines().enumerate() {
        let line = raw.trim();
        if line.is_empty() || line.starts_with('c') {
            continue;
        }
        let (del, lits) = parse_proof_line(line, i + 1)?;
        for &l in &lits {
            ck.ensure_var(l);
        }
        if del {
            stats.deletions += 1;
            let k = key(&lits);
            if k.len() == 1 {
                stats.ignored_deletions += 1;
                continue;
            }
            match lookup.get_mut(&k).and_then(|v| v.pop()) {
                Some(id) => {
                    ck.active[id as usize] = false;
                    steps.push(Step::Del(id));
                }
                None => stats.ignored_deletions += 1,
            }
        } else {
            stats.lemmas += 1;
            if lits.is_empty() {
                found_empty = true;
                break;
            }
            let id = ck.add_clause(&lits);
            ck.active[id as usize] = true;
            lookup.entry(key(&lits)).or_default().push(id);
            steps.push(Step::Add(id));
        }
    }
    let _ = found_empty;
    // The final formula must be refuted by unit propagation.
    if !ck.rup(&[]) {
        return Err(DratError(
            "the proof does not derive the empty clause by unit propagation".into(),
        ));
    }
    for &step in steps.iter().rev() {
        match step {
            Step::Del(id) => ck.active[id as usize] = true,
            Step::Add(id) => {
                ck.active[id as usize] = false;
                if !ck.marked[id as usize] {
                    continue;
                }
                stats.checked += 1;
                let lemma = ck.clauses[id as usize].clone();
                if ck.rup(&lemma) {
                    continue;
                }
                stats.rat_checks += 1;
                if !ck.rat(id) {
                    let txt: Vec<String> = lemma.iter().map(|l| l.to_string()).collect();
                    return Err(DratError(format!(
                        "lemma [{}] is neither RUP nor RAT",
                        txt.join(" ")
                    )));
                }
            }
        }
    }
    Ok(stats)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::dimacs::parse_dimacs;

    fn all_four() -> Cnf {
        parse_dimacs("1 2 0\n-1 2 0\n1 -2 0\n-1 -2 0\n").unwrap()
    }

    #[test]
    fn accepts_valid_proof() {
        let st = check_drat(&all_four(), "2 0\n0\n").unwrap();
        assert_eq!(st.lemmas, 2);
        assert_eq!(st.checked, 1);
    }

    #[test]
    fn rejects_bogus_lemma() {
        let cnf = parse_dimacs("1 2 3 0\n-1 2 0\n").unwrap();
        assert!(check_drat(&cnf, "-2 0\n0\n").is_err());
    }

    #[test]
    fn rejects_incomplete_proof() {
        assert!(check_drat(&all_four(), "").is_err());
        let cnf = parse_dimacs("1 2 0\n-1 2 0\n").unwrap();
        assert!(check_drat(&cnf, "2 0\n").is_err());
    }

    #[test]
    fn accepts_lemma_with_fresh_variable() {
        let cnf = parse_dimacs("1 2 0\n-1 2 0\n1 -2 0\n-1 -2 0\n").unwrap();
        let st = check_drat(&cnf, "3 1 0\n2 0\n0\n").unwrap();
        assert_eq!(st.lemmas, 3);
    }

    #[test]
    fn deletion_matters() {
        let cnf = parse_dimacs("1 2 0\n-1 2 0\n1 -2 0\n-1 -2 0\n").unwrap();
        // Deleting (-1 -2) before deriving the empty clause breaks the proof.
        assert!(check_drat(&cnf, "d -1 -2 0\n2 0\n0\n").is_err());
    }
}
