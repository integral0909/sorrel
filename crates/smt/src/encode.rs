//! Translation of preprocessed formulas into SAT clauses plus theory atoms.
//!
//! - Boolean structure is Tseitin encoded.
//! - Bit-vector terms are bit-blasted eagerly.
//! - Arithmetic comparisons become bound atoms on (slack) variables after
//!   linear normalization.
//! - Uninterpreted functions and sorts become EUF nodes and equality atoms.

use crate::bitblast::Gates;
use crate::combine::{Rel, TAtom, TheoryManager};
use crate::euf::Node;
use crate::model::{ArrayValue, FunInterp, Model, Value};
use crate::term::{FunId, Op, Sort, TermId, TermManager};
use sorrel_num::{Int, Rational};
use sorrel_sat::{Lit, Solver, Var};
use std::collections::{BTreeMap, HashMap, HashSet};
use std::rc::Rc;

pub type Poly = BTreeMap<u32, Rational>;

pub struct Encoder {
    pub sat: Solver,
    pub gates: Gates,
    pub th: TheoryManager,
    lits: HashMap<TermId, Lit>,
    bits: HashMap<TermId, Vec<Lit>>,
    nodes: HashMap<TermId, Node>,
    node_terms: Vec<(Node, TermId)>,
    /// Literal of the EUF Boolean atom attached to a node.
    node_bool: HashMap<Node, Lit>,
    leaves: HashMap<TermId, u32>,
    euf_relevant: HashSet<TermId>,
    pub uses_euf: bool,
    pub uses_arith: bool,
    /// Equalities between arrays, for extensionality.
    array_eqs: Vec<(TermId, TermId, Lit)>,
    pub uses_arrays: bool,
}

const SELECT_KEY: u32 = 0x7FFF_FFF0;
const STORE_KEY: u32 = 0x7FFF_FFF1;

fn add_poly(a: &mut Poly, v: u32, c: &Rational) {
    let e = a.entry(v).or_insert_with(Rational::zero);
    *e = &*e + c;
    if e.is_zero() {
        a.remove(&v);
    }
}

impl Default for Encoder {
    fn default() -> Self {
        Encoder::new()
    }
}

impl Encoder {
    pub fn new() -> Encoder {
        let mut sat = Solver::new();
        let gates = Gates::new(&mut sat);
        Encoder {
            sat,
            gates,
            th: TheoryManager::new(),
            lits: HashMap::new(),
            bits: HashMap::new(),
            nodes: HashMap::new(),
            node_terms: Vec::new(),
            node_bool: HashMap::new(),
            leaves: HashMap::new(),
            euf_relevant: HashSet::new(),
            uses_euf: false,
            uses_arith: false,
            array_eqs: Vec::new(),
            uses_arrays: false,
        }
    }

    /// Marks terms that must be represented in EUF: arguments of
    /// uninterpreted functions and array operations, and those
    /// applications themselves.
    pub fn scan(&mut self, tm: &TermManager, roots: &[TermId]) {
        let mut stack: Vec<TermId> = roots.to_vec();
        let mut seen = HashSet::new();
        while let Some(t) = stack.pop() {
            if !seen.insert(t) {
                continue;
            }
            let d = tm.data(t);
            let is_app = (matches!(d.op, Op::Uf(_)) && !d.args.is_empty())
                || matches!(d.op, Op::Select | Op::Store);
            if is_app {
                self.euf_relevant.insert(t);
                self.euf_relevant.extend(d.args.iter().copied());
            }
            if let Sort::Uninterpreted(_) | Sort::Array(_) = d.sort {
                self.euf_relevant.insert(t);
            }
            stack.extend(d.args.iter().copied());
        }
    }

    fn new_var(&mut self) -> Var {
        self.sat.new_var()
    }

    /// Asserts a Boolean term at the top level.
    pub fn assert_term(&mut self, tm: &TermManager, t: TermId) -> Result<(), String> {
        match tm.op(t) {
            Op::And => {
                for &a in tm.args(t) {
                    self.assert_term(tm, a)?;
                }
            }
            Op::Or => {
                let mut c = Vec::new();
                for &a in tm.args(t) {
                    c.push(self.lit(tm, a)?);
                }
                self.sat.add_clause(&c);
            }
            _ => {
                let l = self.lit(tm, t)?;
                self.sat.add_clause(&[l]);
            }
        }
        Ok(())
    }

    /// The literal equivalent to a Boolean term.
    pub fn lit(&mut self, tm: &TermManager, t: TermId) -> Result<Lit, String> {
        if let Some(&l) = self.lits.get(&t) {
            return Ok(l);
        }
        let d = tm.data(t);
        let args = d.args.clone();
        let l = match &d.op {
            Op::True => self.gates.tru(),
            Op::False => self.gates.fls(),
            Op::Not => !self.lit(tm, args[0])?,
            Op::And | Op::Or => {
                let mut ls = Vec::with_capacity(args.len());
                for &a in &args {
                    ls.push(self.lit(tm, a)?);
                }
                if d.op == Op::And {
                    self.gates.and_n(&mut self.sat, &ls)
                } else {
                    self.gates.or_n(&mut self.sat, &ls)
                }
            }
            Op::Implies => {
                let mut ls = Vec::new();
                for (i, &a) in args.iter().enumerate() {
                    let l = self.lit(tm, a)?;
                    ls.push(if i + 1 < args.len() { !l } else { l });
                }
                self.gates.or_n(&mut self.sat, &ls)
            }
            Op::Xor => {
                let mut acc = self.lit(tm, args[0])?;
                for &a in &args[1..] {
                    let l = self.lit(tm, a)?;
                    acc = self.gates.xor(&mut self.sat, acc, l);
                }
                acc
            }
            Op::Ite => {
                let c = self.lit(tm, args[0])?;
                let a = self.lit(tm, args[1])?;
                let b = self.lit(tm, args[2])?;
                self.gates.mux(&mut self.sat, c, a, b)
            }
            Op::Eq => {
                if args.len() != 2 {
                    let mut ls = Vec::new();
                    for w in args.windows(2) {
                        let e = self.eq_lit(tm, w[0], w[1])?;
                        ls.push(e);
                    }
                    self.gates.and_n(&mut self.sat, &ls)
                } else {
                    self.eq_lit(tm, args[0], args[1])?
                }
            }
            Op::Distinct => {
                let mut ls = Vec::new();
                for i in 0..args.len() {
                    for j in i + 1..args.len() {
                        ls.push(!self.eq_lit(tm, args[i], args[j])?);
                    }
                }
                self.gates.and_n(&mut self.sat, &ls)
            }
            Op::Uf(_) => {
                if args.is_empty() {
                    let v = self.new_var();
                    if self.euf_relevant.contains(&t) {
                        self.lits.insert(t, v.positive());
                        self.euf_node(tm, t)?;
                    }
                    v.positive()
                } else {
                    // Predicate application: an EUF Boolean atom.
                    let n = self.euf_node(tm, t)?;
                    self.node_bool[&n]
                }
            }
            Op::Le | Op::Lt | Op::Ge | Op::Gt => {
                let rel = match d.op {
                    Op::Le => Rel::Le,
                    Op::Lt => Rel::Lt,
                    Op::Ge => Rel::Ge,
                    _ => Rel::Gt,
                };
                let mut p = self.linearize(tm, args[0])?;
                let q = self.linearize(tm, args[1])?;
                for (v, c) in &q.0 {
                    add_poly(&mut p.0, *v, &-c);
                }
                let rhs = &q.1 - &p.1;
                self.rel_lit(&p.0, rel, &rhs)?
            }
            Op::BvUlt
            | Op::BvUle
            | Op::BvUgt
            | Op::BvUge
            | Op::BvSlt
            | Op::BvSle
            | Op::BvSgt
            | Op::BvSge => {
                let a = self.bv(tm, args[0])?;
                let b = self.bv(tm, args[1])?;
                let s = &mut self.sat;
                let g = &mut self.gates;
                match d.op {
                    Op::BvUlt => g.ult(s, &a, &b),
                    Op::BvUle => g.ule(s, &a, &b),
                    Op::BvUgt => g.ult(s, &b, &a),
                    Op::BvUge => g.ule(s, &b, &a),
                    Op::BvSlt => g.slt(s, &a, &b),
                    Op::BvSle => g.sle(s, &a, &b),
                    Op::BvSgt => g.slt(s, &b, &a),
                    _ => g.sle(s, &b, &a),
                }
            }
            Op::Select => {
                let n = self.euf_node(tm, t)?;
                self.node_bool[&n]
            }
            op => return Err(format!("unsupported Boolean operator '{}'", op.name())),
        };
        self.lits.insert(t, l);
        Ok(l)
    }

    fn rel_lit(&mut self, poly: &Poly, rel: Rel, rhs: &Rational) -> Result<Lit, String> {
        self.uses_arith = true;
        let p: Vec<(u32, Rational)> = poly.iter().map(|(v, c)| (*v, c.clone())).collect();
        let consts = (self.gates.tru(), self.gates.fls());
        let sat = &mut self.sat;
        let mut nv = || sat.new_var();
        Ok(self.th.linear_lit(&p, rel, rhs, consts, &mut nv))
    }

    fn eq_lit(&mut self, tm: &TermManager, a: TermId, b: TermId) -> Result<Lit, String> {
        let sort = tm.sort(a).clone();
        match sort {
            Sort::Bool => {
                let la = self.lit(tm, a)?;
                let lb = self.lit(tm, b)?;
                Ok(self.gates.iff(&mut self.sat, la, lb))
            }
            Sort::BitVec(_) => {
                let x = self.bv(tm, a)?;
                let y = self.bv(tm, b)?;
                Ok(self.gates.eq(&mut self.sat, &x, &y))
            }
            Sort::Int | Sort::Real => {
                let mut p = self.linearize(tm, a)?;
                let q = self.linearize(tm, b)?;
                for (v, c) in &q.0 {
                    add_poly(&mut p.0, *v, &-c);
                }
                let rhs = &q.1 - &p.1;
                let le = self.rel_lit(&p.0, Rel::Le, &rhs)?;
                let ge = self.rel_lit(&p.0, Rel::Ge, &rhs)?;
                let g = self.gates.and(&mut self.sat, le, ge);
                if self.euf_relevant.contains(&a) && self.euf_relevant.contains(&b) {
                    let na = self.euf_node(tm, a)?;
                    let nb = self.euf_node(tm, b)?;
                    return Ok(self.euf_eq_atom(na, nb, Some(g)));
                }
                Ok(g)
            }
            Sort::Uninterpreted(_) => {
                let na = self.euf_node(tm, a)?;
                let nb = self.euf_node(tm, b)?;
                Ok(self.euf_eq_atom(na, nb, None))
            }
            Sort::Array(_) => {
                let na = self.euf_node(tm, a)?;
                let nb = self.euf_node(tm, b)?;
                let l = self.euf_eq_atom(na, nb, None);
                if na != nb {
                    self.array_eqs.push((a, b, l));
                }
                Ok(l)
            }
        }
    }

    /// An EUF equality atom; `def` ties it to an existing literal.
    fn euf_eq_atom(&mut self, a: Node, b: Node, def: Option<Lit>) -> Lit {
        if a == b {
            return self.gates.tru();
        }
        let key = if a < b { (a, b) } else { (b, a) };
        if let Some(&l) = self.th.eq_atoms.get(&key) {
            return l;
        }
        let v = self.new_var();
        let l = v.positive();
        if let Some(g) = def {
            self.sat.add_clause(&[!l, g]);
            self.sat.add_clause(&[l, !g]);
        }
        self.th.set_atom(v, TAtom::EufEq(key.0, key.1));
        self.th.eq_atoms.insert(key, l);
        self.th.euf.add_eq_atom(key.0, key.1, l);
        l
    }

    /// The EUF node for a term (creating it and its links on first use).
    fn euf_node(&mut self, tm: &TermManager, t: TermId) -> Result<Node, String> {
        if let Some(&n) = self.nodes.get(&t) {
            return Ok(n);
        }
        self.uses_euf = true;
        let d = tm.data(t);
        let sort = d.sort.clone();
        let n = match &d.op {
            Op::Uf(f) if !d.args.is_empty() => {
                let f = f.0;
                let args = d.args.clone();
                let mut ns = Vec::with_capacity(args.len());
                for &a in &args {
                    ns.push(self.euf_node(tm, a)?);
                }
                self.th.euf.add_node(f, ns)
            }
            Op::Select | Op::Store => {
                self.uses_arrays = true;
                let key = if d.op == Op::Select {
                    SELECT_KEY
                } else {
                    STORE_KEY
                };
                let args = d.args.clone();
                let mut ns = Vec::with_capacity(args.len());
                for &a in &args {
                    ns.push(self.euf_node(tm, a)?);
                }
                self.th.euf.add_node(key, ns)
            }
            _ => self.th.euf.add_node(0x8000_0000 | t.0, vec![]),
        };
        self.nodes.insert(t, n);
        self.node_terms.push((n, t));
        match sort {
            Sort::Bool => {
                let v = self.new_var();
                self.th.set_atom(v, TAtom::EufBool(n));
                self.node_bool.insert(n, v.positive());
                // Link non-predicate Boolean terms to their own literal.
                let is_pred =
                    (matches!(d.op, Op::Uf(_)) && !d.args.is_empty()) || d.op == Op::Select;
                if !is_pred {
                    let l = self.lit(tm, t)?;
                    let tv = v.positive();
                    self.sat.add_clause(&[!tv, l]);
                    self.sat.add_clause(&[tv, !l]);
                }
                let t_node = self.th.euf_true;
                let f_node = self.th.euf_false;
                self.th.euf.add_eq_atom(n, t_node, v.positive());
                self.th.euf.add_eq_atom(n, f_node, v.negative());
            }
            Sort::Int | Sort::Real => {
                let (p, c) = self.linearize(tm, t)?;
                let mut poly: Vec<(u32, Rational)> = p.into_iter().collect();
                if !c.is_zero() || poly.is_empty() {
                    // Constants and offsets need a variable fixed by bounds.
                    let k = self.const_var(&c, sort == Sort::Int)?;
                    poly.push((k, Rational::one()));
                    poly.sort_by_key(|e| e.0);
                }
                let v = self.th.arith.var_for_poly(poly);
                self.th.shared.push((n, v));
            }
            Sort::BitVec(_) => {
                return Err("unsupported: bit-vectors inside uninterpreted functions".into());
            }
            Sort::Array(p) => {
                self.uses_arrays = true;
                if matches!(p.0, Sort::BitVec(_) | Sort::Array(_))
                    || matches!(p.1, Sort::BitVec(_) | Sort::Array(_))
                {
                    return Err("unsupported: arrays over bit-vectors or nested arrays".into());
                }
            }
            Sort::Uninterpreted(_) => {}
        }
        Ok(n)
    }

    /// An arithmetic variable fixed to the constant `c` by unit bounds.
    fn const_var(&mut self, c: &Rational, is_int: bool) -> Result<u32, String> {
        let v = self.th.arith.new_var(is_int);
        let consts = (self.gates.tru(), self.gates.fls());
        let p = vec![(v, Rational::one())];
        let sat = &mut self.sat;
        let mut nv = || sat.new_var();
        let le = self.th.linear_lit(&p, Rel::Le, c, consts, &mut nv);
        let ge = self.th.linear_lit(&p, Rel::Ge, c, consts, &mut nv);
        self.sat.add_clause(&[le]);
        self.sat.add_clause(&[ge]);
        self.uses_arith = true;
        Ok(v)
    }

    /// Linear form (polynomial, constant) of an arithmetic term.
    pub fn linearize(&mut self, tm: &TermManager, t: TermId) -> Result<(Poly, Rational), String> {
        let d = tm.data(t);
        let args = d.args.clone();
        Ok(match &d.op {
            Op::IntConst(v) => (Poly::new(), Rational::from_int(v.clone())),
            Op::RealConst(v) => (Poly::new(), v.clone()),
            Op::Add | Op::Sub => {
                let (mut p, mut c) = self.linearize(tm, args[0])?;
                if args.len() == 1 && d.op == Op::Sub {
                    return Ok((p.into_iter().map(|(v, x)| (v, -x)).collect(), -c));
                }
                for &a in &args[1..] {
                    let (q, k) = self.linearize(tm, a)?;
                    let sign = if d.op == Op::Add {
                        Rational::one()
                    } else {
                        -Rational::one()
                    };
                    for (v, x) in &q {
                        add_poly(&mut p, *v, &(x * &sign));
                    }
                    c = &c + &(&k * &sign);
                }
                (p, c)
            }
            Op::Neg => {
                let (p, c) = self.linearize(tm, args[0])?;
                (p.into_iter().map(|(v, x)| (v, -x)).collect(), -c)
            }
            Op::Mul => {
                let mut acc_p = Poly::new();
                let mut acc_c = Rational::one();
                let mut nonconst = false;
                for &a in &args {
                    let (p, c) = self.linearize(tm, a)?;
                    if p.is_empty() {
                        acc_p = acc_p.into_iter().map(|(v, x)| (v, &x * &c)).collect();
                        acc_c = &acc_c * &c;
                    } else {
                        if nonconst {
                            return Err("unsupported: nonlinear multiplication".into());
                        }
                        nonconst = true;
                        // acc is a constant acc_c here.
                        acc_p = p.into_iter().map(|(v, x)| (v, &x * &acc_c)).collect();
                        acc_c = &c * &acc_c;
                    }
                    acc_p.retain(|_, x| !x.is_zero());
                }
                (acc_p, acc_c)
            }
            Op::Div => {
                let (mut p, mut c) = self.linearize(tm, args[0])?;
                for &a in &args[1..] {
                    let (q, k) = self.linearize(tm, a)?;
                    if !q.is_empty() || k.is_zero() {
                        return Err("unsupported: division by a non-constant".into());
                    }
                    p = p.into_iter().map(|(v, x)| (v, &x / &k)).collect();
                    c = &c / &k;
                }
                (p, c)
            }
            Op::ToReal => self.linearize(tm, args[0])?,
            Op::Uf(_) | Op::Ite | Op::Select => {
                let v = self.leaf(tm, t)?;
                let mut p = Poly::new();
                p.insert(v, Rational::one());
                (p, Rational::zero())
            }
            op => return Err(format!("unsupported arithmetic operator '{}'", op.name())),
        })
    }

    fn leaf(&mut self, tm: &TermManager, t: TermId) -> Result<u32, String> {
        if let Some(&v) = self.leaves.get(&t) {
            return Ok(v);
        }
        if matches!(tm.op(t), Op::Ite) {
            return Err("internal: arithmetic ite was not lifted".into());
        }
        let is_int = *tm.sort(t) == Sort::Int;
        let v = self.th.arith.new_var(is_int);
        if is_int {
            self.th.int_vars.push(v);
        }
        self.leaves.insert(t, v);
        self.uses_arith = true;
        if self.euf_relevant.contains(&t) {
            self.euf_node(tm, t)?;
        }
        Ok(v)
    }

    /// Bits of a bit-vector term, least significant first.
    pub fn bv(&mut self, tm: &TermManager, t: TermId) -> Result<Vec<Lit>, String> {
        if let Some(b) = self.bits.get(&t) {
            return Ok(b.clone());
        }
        let d = tm.data(t);
        let args = d.args.clone();
        let w = d.sort.bv_width().unwrap() as usize;
        let mut a = Vec::new();
        for &x in &args {
            if tm.sort(x).bv_width().is_some() {
                a.push(self.bv(tm, x)?);
            } else {
                a.push(Vec::new());
            }
        }
        let s = &mut self.sat;
        let g = &mut self.gates;
        let out: Vec<Lit> = match &d.op {
            Op::Uf(_) if args.is_empty() => (0..w).map(|_| s.new_var().positive()).collect(),
            Op::BvConst(v, _) => g.const_bits(&v.to_bits(w)),
            Op::Ite => {
                let c = self.lit(tm, args[0])?;
                let s = &mut self.sat;
                let g = &mut self.gates;
                g.mux_bits(s, c, &a[1], &a[2])
            }
            Op::BvNot => g.not_bits(&a[0]),
            Op::BvAnd | Op::BvOr | Op::BvXor | Op::BvNand | Op::BvNor | Op::BvXnor => (0..w)
                .map(|i| {
                    let (x, y) = (a[0][i], a[1][i]);
                    match d.op {
                        Op::BvAnd => g.and(s, x, y),
                        Op::BvOr => g.or(s, x, y),
                        Op::BvXor => g.xor(s, x, y),
                        Op::BvNand => !g.and(s, x, y),
                        Op::BvNor => !g.or(s, x, y),
                        _ => g.iff(s, x, y),
                    }
                })
                .collect(),
            Op::BvNeg => g.neg(s, &a[0]),
            Op::BvAdd => {
                let f = g.fls();
                g.add(s, &a[0], &a[1], f).0
            }
            Op::BvSub => g.sub(s, &a[0], &a[1]),
            Op::BvMul => g.mul(s, &a[0], &a[1]),
            Op::BvUdiv => g.udivrem(s, &a[0], &a[1]).0,
            Op::BvUrem => g.udivrem(s, &a[0], &a[1]).1,
            Op::BvSdiv | Op::BvSrem | Op::BvSmod => {
                let (x, y) = (&a[0], &a[1]);
                let (ms, mt) = (x[w - 1], y[w - 1]);
                let nx = g.neg(s, x);
                let ny = g.neg(s, y);
                let ax = g.mux_bits(s, ms, &nx, x);
                let ay = g.mux_bits(s, mt, &ny, y);
                let (q, r) = g.udivrem(s, &ax, &ay);
                match d.op {
                    Op::BvSdiv => {
                        let nq = g.neg(s, &q);
                        let diff = g.xor(s, ms, mt);
                        g.mux_bits(s, diff, &nq, &q)
                    }
                    Op::BvSrem => {
                        let nr = g.neg(s, &r);
                        g.mux_bits(s, ms, &nr, &r)
                    }
                    _ => {
                        let zero: Vec<Lit> = vec![g.fls(); w];
                        let is_zero = g.eq(s, &r, &zero);
                        let nr = g.neg(s, &r);
                        let f = g.fls();
                        let nr_plus_t = g.add(s, &nr, y, f).0;
                        let r_plus_t = g.add(s, &r, y, f).0;
                        // case analysis on signs
                        let neg_t = g.mux_bits(s, ms, &nr, &r_plus_t); // mt: ms ? -u : u + t
                        let pos_t = g.mux_bits(s, ms, &nr_plus_t, &r); // !mt: ms ? -u + t : u
                        let sel = g.mux_bits(s, mt, &neg_t, &pos_t);
                        g.mux_bits(s, is_zero, &r, &sel)
                    }
                }
            }
            Op::BvShl => g.shift(s, &a[0], &a[1], 0),
            Op::BvLshr => g.shift(s, &a[0], &a[1], 1),
            Op::BvAshr => g.shift(s, &a[0], &a[1], 2),
            Op::BvComp => vec![g.eq(s, &a[0], &a[1])],
            Op::Concat => {
                let mut v = a[1].clone();
                v.extend_from_slice(&a[0]);
                v
            }
            Op::Extract(i, j) => a[0][*j as usize..=*i as usize].to_vec(),
            Op::ZeroExtend(k) => {
                let mut v = a[0].clone();
                v.extend(std::iter::repeat_n(g.fls(), *k as usize));
                v
            }
            Op::SignExtend(k) => {
                let mut v = a[0].clone();
                let m = *v.last().unwrap();
                v.extend(std::iter::repeat_n(m, *k as usize));
                v
            }
            Op::RotateLeft(k) | Op::RotateRight(k) => {
                let k = *k as usize % w;
                (0..w)
                    .map(|i| match d.op {
                        Op::RotateLeft(_) => a[0][(i + w - k) % w],
                        _ => a[0][(i + k) % w],
                    })
                    .collect()
            }
            Op::Repeat(k) => {
                let mut v = Vec::new();
                for _ in 0..*k {
                    v.extend_from_slice(&a[0]);
                }
                v
            }
            Op::Uf(_) => return Err("unsupported: uninterpreted functions over bit-vectors".into()),
            op => return Err(format!("unsupported bit-vector operator '{}'", op.name())),
        };
        debug_assert_eq!(out.len(), w);
        self.bits.insert(t, out.clone());
        Ok(out)
    }

    /// Instantiates the array axioms over the finite set of index terms:
    /// read-over-write for every store and index, extensionality through a
    /// fresh witness index for every array equality, and a select of every
    /// array term at every index (so models can be read off EUF).
    pub fn encode_arrays(&mut self, tm: &mut TermManager) -> Result<(), String> {
        if !self.uses_arrays {
            return Ok(());
        }
        // Extensionality witnesses first: they extend the index set.
        let eqs = std::mem::take(&mut self.array_eqs);
        let mut ext = Vec::new();
        for (a, b, l) in eqs {
            let idx_sort = match tm.sort(a) {
                Sort::Array(p) => p.0.clone(),
                _ => unreachable!(),
            };
            let k = tm.fresh_const("ext", idx_sort);
            let sa = tm.mk(Op::Select, vec![a, k])?;
            let sb = tm.mk(Op::Select, vec![b, k])?;
            self.euf_relevant.extend([k, sa, sb]);
            ext.push((sa, sb, l));
        }
        for (sa, sb, l) in ext {
            let e = self.eq_lit(tm, sa, sb)?;
            self.sat.add_clause(&[l, !e]);
        }
        // Collect arrays and indices (iterate until no new terms appear).
        let mut done_pairs: HashSet<(TermId, TermId)> = HashSet::new();
        let mut done_row: HashSet<(TermId, TermId)> = HashSet::new();
        loop {
            let mut arrays: Vec<TermId> = Vec::new();
            let mut indices: HashMap<Sort, Vec<TermId>> = HashMap::new();
            let mut stores: Vec<TermId> = Vec::new();
            for &(_, t) in &self.node_terms {
                if let Sort::Array(_) = tm.sort(t) {
                    arrays.push(t);
                }
                match tm.op(t) {
                    Op::Select => {
                        let i = tm.args(t)[1];
                        indices.entry(tm.sort(i).clone()).or_default().push(i);
                    }
                    Op::Store => {
                        let i = tm.args(t)[1];
                        indices.entry(tm.sort(i).clone()).or_default().push(i);
                        stores.push(t);
                    }
                    _ => {}
                }
            }
            for v in indices.values_mut() {
                v.sort();
                v.dedup();
            }
            if arrays.len() * indices.values().map(|v| v.len()).sum::<usize>() > 200_000 {
                return Err("unsupported: array instantiation too large".into());
            }
            let before = self.node_terms.len();
            for &arr in &arrays {
                let isort = match tm.sort(arr) {
                    Sort::Array(p) => p.0.clone(),
                    _ => unreachable!(),
                };
                for &j in indices.get(&isort).map(|v| v.as_slice()).unwrap_or(&[]) {
                    if done_pairs.insert((arr, j)) {
                        let sel = tm.mk(Op::Select, vec![arr, j])?;
                        self.euf_relevant.insert(sel);
                        self.euf_node(tm, sel)?;
                    }
                }
            }
            for &st in &stores {
                let (a, i, v) = (tm.args(st)[0], tm.args(st)[1], tm.args(st)[2]);
                if done_row.insert((st, i)) {
                    let si = tm.mk(Op::Select, vec![st, i])?;
                    self.euf_relevant.insert(si);
                    let e = self.eq_lit(tm, si, v)?;
                    self.sat.add_clause(&[e]);
                }
                let isort = tm.sort(i).clone();
                for &j in indices.get(&isort).map(|v| v.as_slice()).unwrap_or(&[]) {
                    if j == i || !done_row.insert((st, j)) {
                        continue;
                    }
                    let sj = tm.mk(Op::Select, vec![st, j])?;
                    let aj = tm.mk(Op::Select, vec![a, j])?;
                    self.euf_relevant.extend([sj, aj]);
                    let same = self.eq_lit(tm, i, j)?;
                    let row = self.eq_lit(tm, sj, aj)?;
                    self.sat.add_clause(&[same, row]);
                }
            }
            if self.node_terms.len() == before {
                break;
            }
        }
        Ok(())
    }

    /// Builds a model for the user's declared symbols after SAT.
    pub fn build_model(&self, tm: &TermManager) -> Model {
        let mut model = Model::default();
        let arith_vals = self.th.arith_model();
        let lit_val = |l: Lit| self.sat.model_lit(l);
        // Values of EUF nodes.
        let mut class_ids: HashMap<(Rc<str>, Node), u32> = HashMap::new();
        let mut next_id: HashMap<Rc<str>, u32> = HashMap::new();
        let mut node_value: HashMap<Node, Value> = HashMap::new();
        let shared: HashMap<Node, u32> = self.th.shared.iter().copied().collect();
        for &(n, t) in &self.node_terms {
            let sort = tm.sort(t);
            let v = match sort {
                Sort::Bool => Value::Bool(lit_val(self.node_bool[&n])),
                Sort::Int | Sort::Real => Value::Num(arith_vals[shared[&n] as usize].clone()),
                Sort::Uninterpreted(name) => {
                    let r = self.th.euf.root(n);
                    let key = (name.clone(), r);
                    let id = match class_ids.get(&key) {
                        Some(&i) => i,
                        None => {
                            let c = next_id.entry(name.clone()).or_insert(0);
                            let i = *c;
                            *c += 1;
                            class_ids.insert(key, i);
                            i
                        }
                    };
                    Value::Uninterp(name.clone(), id)
                }
                _ => Value::default_for(sort),
            };
            node_value.insert(n, v);
        }
        // Arrays: read entries off the select nodes of each array class.
        let mut entries: HashMap<Node, Vec<(Value, Value)>> = HashMap::new();
        for &(n, t) in &self.node_terms {
            if *tm.op(t) == Op::Select {
                let arr = self.nodes[&tm.args(t)[0]];
                let idx = self.nodes[&tm.args(t)[1]];
                entries
                    .entry(self.th.euf.root(arr))
                    .or_default()
                    .push((node_value[&idx].clone(), node_value[&n].clone()));
            }
        }
        for &(n, t) in &self.node_terms {
            if let Sort::Array(p) = tm.sort(t) {
                let es = entries
                    .get(&self.th.euf.root(n))
                    .cloned()
                    .unwrap_or_default();
                let v = Value::Array(Rc::new(ArrayValue::new(Value::default_for(&p.1), es)));
                node_value.insert(n, v);
            }
        }
        let mut apps: HashMap<FunId, Vec<(Vec<Value>, Value)>> = HashMap::new();
        for &(n, t) in &self.node_terms {
            if let Op::Uf(f) = tm.op(t) {
                if !tm.args(t).is_empty() {
                    let args: Vec<Value> = tm
                        .args(t)
                        .iter()
                        .map(|a| node_value[&self.nodes[a]].clone())
                        .collect();
                    apps.entry(*f)
                        .or_default()
                        .push((args, node_value[&n].clone()));
                }
            }
        }
        for (f, decl) in tm.funs() {
            if decl.args.is_empty() {
                let t = match tm_lookup_const(tm, f) {
                    Some(t) => t,
                    None => {
                        model.consts.insert(f, Value::default_for(&decl.ret));
                        continue;
                    }
                };
                let v = match &decl.ret {
                    Sort::Bool => match self.lits.get(&t) {
                        Some(&l) => Value::Bool(lit_val(l)),
                        None => Value::Bool(false),
                    },
                    Sort::Int | Sort::Real => match self.leaves.get(&t) {
                        Some(&v) => Value::Num(arith_vals[v as usize].clone()),
                        None => match self.nodes.get(&t) {
                            Some(n) => node_value[n].clone(),
                            None => Value::Num(Rational::zero()),
                        },
                    },
                    Sort::BitVec(w) => match self.bits.get(&t) {
                        Some(bits) => {
                            let bs: Vec<bool> = bits.iter().map(|&l| lit_val(l)).collect();
                            Value::Bv(Int::from_bits(&bs), *w)
                        }
                        None => Value::default_for(&decl.ret),
                    },
                    Sort::Uninterpreted(_) => match self.nodes.get(&t) {
                        Some(n) => node_value[n].clone(),
                        None => Value::default_for(&decl.ret),
                    },
                    Sort::Array(_) => match self.nodes.get(&t) {
                        Some(n) => node_value[n].clone(),
                        None => Value::default_for(&decl.ret),
                    },
                };
                model.consts.insert(f, v);
            } else {
                let mut entries: Vec<(Vec<Value>, Value)> = Vec::new();
                for (k, v) in apps.remove(&f).unwrap_or_default() {
                    if !entries.iter().any(|e| e.0 == k) {
                        entries.push((k, v));
                    }
                }
                let default = entries
                    .first()
                    .map(|e| e.1.clone())
                    .unwrap_or_else(|| Value::default_for(&decl.ret));
                model.funs.insert(f, FunInterp { entries, default });
            }
        }
        model
    }
}

fn tm_lookup_const(tm: &TermManager, f: FunId) -> Option<TermId> {
    tm.lookup(&Op::Uf(f), &[])
}
