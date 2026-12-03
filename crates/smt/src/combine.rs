//! The theory manager: dispatches assigned literals to EUF and arithmetic,
//! collects propagations and conflicts, and combines the two theories.
//!
//! Combination is Nelson-Oppen style over the shared terms (arithmetic
//! terms that also occur in EUF). It is model based: on a complete
//! assignment, any two shared terms whose arithmetic values agree but
//! whose EUF classes differ (or the other way round) get a new equality
//! atom. The atom is defined in arithmetic by `e <-> (x - y <= 0 and
//! x - y >= 0)` and registered with EUF, so the SAT search can decide it
//! and both theories see the decision.

use crate::arith::{Arith, AtomKind, DeltaRat, IntAction};
use crate::euf::{Euf, Node};
use sorrel_num::{Int, Rational};
use sorrel_sat::{LBool, Lit, Theory, TheoryCtx, Var};
use std::collections::HashMap;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum TAtom {
    None,
    EufEq(Node, Node),
    /// A Boolean term inside EUF: the variable is true iff the node is
    /// equal to the `true` node.
    EufBool(Node),
    Arith(u32),
}

#[derive(Default, Clone, Debug)]
pub struct CombineStats {
    pub shared_eqs: u64,
    pub final_checks: u64,
}

pub struct TheoryManager {
    pub euf: Euf,
    pub arith: Arith,
    pub atoms: Vec<TAtom>,
    pub euf_true: Node,
    pub euf_false: Node,
    /// Shared terms: EUF node and the arithmetic variable for the same term.
    pub shared: Vec<(Node, u32)>,
    /// Equality atoms between EUF nodes (ordered pair) and their literal.
    pub eq_atoms: HashMap<(Node, Node), Lit>,
    /// Original integer variables (checked for integrality).
    pub int_vars: Vec<u32>,
    pub stats: CombineStats,
    arith_dirty: bool,
}

/// Normalized linear constraint `sum(poly) <kind> bound`.
pub struct NormAtom {
    pub poly: Vec<(u32, Rational)>,
    pub kind: AtomKind,
    pub bound: Rational,
    /// The constraint is the negation of the atom (strict inequalities).
    pub negated: bool,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Rel {
    Le,
    Lt,
    Ge,
    Gt,
}

impl Rel {
    fn flip(self) -> Rel {
        match self {
            Rel::Le => Rel::Ge,
            Rel::Lt => Rel::Gt,
            Rel::Ge => Rel::Le,
            Rel::Gt => Rel::Lt,
        }
    }
}

pub enum Normalized {
    Const(bool),
    Atom(NormAtom),
}

impl Default for TheoryManager {
    fn default() -> Self {
        TheoryManager::new()
    }
}

impl TheoryManager {
    pub fn new() -> TheoryManager {
        let mut euf = Euf::new();
        let t = euf.add_node(u32::MAX, vec![]);
        let f = euf.add_node(u32::MAX - 1, vec![]);
        euf.add_axiom_diseq(t, f);
        TheoryManager {
            euf,
            arith: Arith::new(),
            atoms: Vec::new(),
            euf_true: t,
            euf_false: f,
            shared: Vec::new(),
            eq_atoms: HashMap::new(),
            int_vars: Vec::new(),
            stats: CombineStats::default(),
            arith_dirty: false,
        }
    }

    pub fn set_atom(&mut self, v: Var, a: TAtom) {
        if self.atoms.len() <= v.index() {
            self.atoms.resize(v.index() + 1, TAtom::None);
        }
        self.atoms[v.index()] = a;
    }

    fn atom_of(&self, v: Var) -> TAtom {
        self.atoms.get(v.index()).copied().unwrap_or(TAtom::None)
    }

    /// Normalizes `sum(poly) rel rhs`.
    pub fn normalize(&self, poly: &[(u32, Rational)], rel: Rel, rhs: &Rational) -> Normalized {
        if poly.is_empty() {
            let z = Rational::zero();
            return Normalized::Const(match rel {
                Rel::Le => z <= *rhs,
                Rel::Lt => z < *rhs,
                Rel::Ge => z >= *rhs,
                Rel::Gt => z > *rhs,
            });
        }
        let all_int = poly.iter().all(|(v, _)| self.arith.is_int(*v));
        let mut p: Vec<(u32, Rational)> = poly.to_vec();
        let mut r = rhs.clone();
        let mut rel = rel;
        if all_int {
            let mut l = Int::one();
            for (_, c) in &p {
                l = l.lcm(c.denom());
            }
            let lr = Rational::from_int(l);
            let mut g = Int::zero();
            for (_, c) in p.iter_mut() {
                *c = &*c * &lr;
                g = g.gcd(c.numer());
            }
            let gr = Rational::from_int(g);
            for (_, c) in p.iter_mut() {
                *c = &*c / &gr;
            }
            r = &(&r * &lr) / &gr;
        }
        if p[0].1.is_negative() {
            for (_, c) in p.iter_mut() {
                *c = -&*c;
            }
            r = -r;
            rel = rel.flip();
        }
        if !all_int && !p[0].1.is_one() {
            let f = p[0].1.clone();
            for (_, c) in p.iter_mut() {
                *c = &*c / &f;
            }
            r = &r / &f;
        }
        let (kind, bound, negated) = if all_int {
            let one = Int::one();
            match rel {
                Rel::Le => (AtomKind::Le, Rational::from_int(r.floor()), false),
                Rel::Lt => (AtomKind::Le, Rational::from_int(r.ceil() - one), false),
                Rel::Ge => (AtomKind::Ge, Rational::from_int(r.ceil()), false),
                Rel::Gt => (AtomKind::Ge, Rational::from_int(r.floor() + one), false),
            }
        } else {
            match rel {
                Rel::Le => (AtomKind::Le, r, false),
                Rel::Ge => (AtomKind::Ge, r, false),
                Rel::Lt => (AtomKind::Ge, r, true),
                Rel::Gt => (AtomKind::Le, r, true),
            }
        };
        Normalized::Atom(NormAtom {
            poly: p,
            kind,
            bound,
            negated,
        })
    }

    /// Returns the literal for a normalized atom, creating the atom (and
    /// a SAT variable via `new_var`) if needed.
    pub fn atom_lit(&mut self, a: NormAtom, new_var: &mut dyn FnMut() -> Var) -> Lit {
        let var = self.arith.var_for_poly(a.poly);
        let lit = match self.arith.find_atom(var, a.kind, &a.bound) {
            Some(l) => l,
            None => {
                let v = new_var();
                let id = self.arith.add_atom(var, a.kind, a.bound, v.positive());
                self.set_atom(v, TAtom::Arith(id));
                v.positive()
            }
        };
        if a.negated {
            !lit
        } else {
            lit
        }
    }

    /// Literal for `sum(poly) rel rhs`; `const_lit` gives the literals
    /// for true/false.
    pub fn linear_lit(
        &mut self,
        poly: &[(u32, Rational)],
        rel: Rel,
        rhs: &Rational,
        const_lit: (Lit, Lit),
        new_var: &mut dyn FnMut() -> Var,
    ) -> Lit {
        match self.normalize(poly, rel, rhs) {
            Normalized::Const(true) => const_lit.0,
            Normalized::Const(false) => const_lit.1,
            Normalized::Atom(a) => self.atom_lit(a, new_var),
        }
    }

    fn concrete_values(&self) -> (Rational, Vec<Rational>) {
        let mut delta = self.arith.compute_delta();
        // Shrink delta so shared terms with different symbolic values keep
        // different concrete values.
        for _ in 0..64 {
            let mut clash = false;
            let mut seen: HashMap<Rational, &DeltaRat> = HashMap::new();
            for &(_, v) in &self.shared {
                let dv = self.arith.value(v);
                let c = dv.concrete(&delta);
                if let Some(prev) = seen.get(&c) {
                    if *prev != dv {
                        clash = true;
                        break;
                    }
                } else {
                    seen.insert(c, dv);
                }
            }
            if !clash {
                break;
            }
            delta = &delta / &Rational::from_i64(2);
        }
        let vals = (0..self.arith.num_vars() as u32)
            .map(|v| self.arith.value(v).concrete(&delta))
            .collect();
        (delta, vals)
    }

    /// Concrete values of all arithmetic variables in the final model.
    pub fn arith_model(&self) -> Vec<Rational> {
        self.concrete_values().1
    }

    fn combination(&mut self, ctx: &mut TheoryCtx) -> bool {
        if self.shared.len() < 2 {
            return false;
        }
        let mut by_value: HashMap<DeltaRat, Vec<(Node, u32)>> = HashMap::new();
        for &(n, v) in &self.shared {
            by_value
                .entry(self.arith.value(v).clone())
                .or_default()
                .push((n, v));
        }
        let mut needed: Vec<((Node, u32), (Node, u32))> = Vec::new();
        // Same value, different classes: link one representative per class
        // in a chain (k classes need k-1 equalities, not k^2).
        for group in by_value.values() {
            let mut reps: Vec<(Node, u32)> = Vec::new();
            for &m in group {
                let r = self.euf.root(m.0);
                if !reps.iter().any(|x| self.euf.root(x.0) == r) {
                    reps.push(m);
                }
            }
            for w in reps.windows(2) {
                needed.push((w[0], w[1]));
            }
        }
        let mut by_class: HashMap<Node, (Node, u32)> = HashMap::new();
        for &(n, v) in &self.shared {
            let r = self.euf.root(n);
            match by_class.get(&r) {
                Some(&(m, w)) => {
                    if self.arith.value(v) != self.arith.value(w) {
                        needed.push(((m, w), (n, v)));
                    }
                }
                None => {
                    by_class.insert(r, (n, v));
                }
            }
        }
        let mut added = false;
        for ((a, va), (b, vb)) in needed {
            let key = if a < b { (a, b) } else { (b, a) };
            if a == b || self.eq_atoms.contains_key(&key) {
                continue;
            }
            self.stats.shared_eqs += 1;
            let e = ctx.new_var();
            // x - y <= 0 and x - y >= 0
            let poly = if va < vb {
                vec![(va, Rational::one()), (vb, -Rational::one())]
            } else {
                vec![(vb, -Rational::one()), (va, Rational::one())]
            };
            let zero = Rational::zero();
            let mut nv = || ctx.new_var();
            let le = match self.normalize(&poly, Rel::Le, &zero) {
                Normalized::Atom(at) => self.atom_lit(at, &mut nv),
                Normalized::Const(_) => unreachable!(),
            };
            let ge = match self.normalize(&poly, Rel::Ge, &zero) {
                Normalized::Atom(at) => self.atom_lit(at, &mut nv),
                Normalized::Const(_) => unreachable!(),
            };
            let el = e.positive();
            // Try the equality the current model suggests first.
            ctx.set_phase(e, self.arith.value(va) == self.arith.value(vb));
            ctx.lemma(vec![!el, le], true);
            ctx.lemma(vec![!el, ge], true);
            ctx.lemma(vec![el, !le, !ge], true);
            self.set_atom(e, TAtom::EufEq(a, b));
            self.eq_atoms.insert(key, el);
            self.euf.add_eq_atom(a, b, el);
            added = true;
        }
        for l in self.euf.out_props.drain(..) {
            ctx.propagate(l);
        }
        added
    }
}

impl Theory for TheoryManager {
    fn push_level(&mut self) {
        self.euf.push_level();
        self.arith.push_level();
    }

    fn backtrack(&mut self, level: usize) {
        self.euf.backtrack(level);
        self.arith.backtrack(level);
        self.euf.out_props.clear();
        self.arith.out_props.clear();
    }

    fn assert_lits(&mut self, lits: &[Lit], ctx: &mut TheoryCtx) {
        for &l in lits {
            let res = match self.atom_of(l.var()) {
                TAtom::None => Ok(()),
                TAtom::EufEq(a, b) => {
                    if l.is_positive() {
                        self.euf.assert_eq(a, b, l)
                    } else {
                        self.euf.assert_diseq(a, b, !l)
                    }
                }
                TAtom::EufBool(n) => {
                    let target = if l.is_positive() {
                        self.euf_true
                    } else {
                        self.euf_false
                    };
                    self.euf.assert_eq(n, target, l)
                }
                TAtom::Arith(id) => {
                    self.arith_dirty = true;
                    let is_undef = |x: Lit| ctx.value(x) == LBool::Undef;
                    self.arith
                        .assert_atom(id, l.is_positive(), &is_undef)
                        .map_err(|e| e.into_iter().map(|x| !x).collect())
                }
            };
            if let Err(clause) = res {
                ctx.conflict(clause);
                return;
            }
        }
        if self.arith_dirty {
            self.arith_dirty = false;
            if let Err(expl) = self.arith.check() {
                ctx.conflict(expl.into_iter().map(|x| !x).collect());
                return;
            }
            let is_undef = |x: Lit| ctx.value(x) == LBool::Undef;
            self.arith.propagate_rows(&is_undef);
        }
        for l in self.euf.out_props.drain(..) {
            ctx.propagate(l);
        }
        for l in self.arith.out_props.drain(..) {
            ctx.propagate(l);
        }
    }

    fn final_check(&mut self, ctx: &mut TheoryCtx) {
        self.stats.final_checks += 1;
        if !self.int_vars.is_empty() {
            let vars = std::mem::take(&mut self.int_vars);
            let action = self.arith.int_check(&vars);
            self.int_vars = vars;
            match action {
                IntAction::Done => {}
                IntAction::Branch {
                    var,
                    bound,
                    prefer_low,
                } => {
                    // Split: var <= bound or var >= bound + 1.
                    let lo = Rational::from_int(bound.clone());
                    let hi = Rational::from_int(bound + Int::one());
                    let mut lits = Vec::new();
                    for (kind, b) in [(AtomKind::Le, lo), (AtomKind::Ge, hi)] {
                        let want = (kind == AtomKind::Le) == prefer_low;
                        let l = match self.arith.find_atom(var, kind, &b) {
                            Some(l) => l,
                            None => {
                                let v = ctx.new_var();
                                ctx.set_phase(v, want);
                                let id = self.arith.add_atom(var, kind, b, v.positive());
                                self.set_atom(v, TAtom::Arith(id));
                                v.positive()
                            }
                        };
                        lits.push(l);
                    }
                    ctx.lemma(lits, false);
                    return;
                }
                IntAction::Cut {
                    poly,
                    bound,
                    antecedents,
                } => {
                    let mut nv = || ctx.new_var();
                    let lit = match self.normalize(&poly, Rel::Ge, &bound) {
                        Normalized::Atom(at) => Some(self.atom_lit(at, &mut nv)),
                        Normalized::Const(true) => None,
                        Normalized::Const(false) => {
                            let clause: Vec<Lit> = antecedents.iter().map(|&a| !a).collect();
                            ctx.conflict(clause);
                            return;
                        }
                    };
                    if let Some(lit) = lit {
                        let mut clause = vec![lit];
                        clause.extend(antecedents.iter().map(|&a| !a));
                        ctx.lemma(clause, false);
                        return;
                    }
                }
            }
        }
        self.combination(ctx);
    }

    fn explain(&mut self, lit: Lit, out: &mut Vec<Lit>) {
        let ok = match self.atom_of(lit.var()) {
            TAtom::EufEq(..) | TAtom::EufBool(_) => self.euf.explain_prop(lit, out),
            TAtom::Arith(_) => self.arith.explain(lit, out),
            TAtom::None => false,
        };
        assert!(ok, "no explanation for theory literal {:?}", lit);
    }
}
