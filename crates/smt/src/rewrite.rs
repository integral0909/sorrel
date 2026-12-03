//! Simplification and preprocessing.
//!
//! [`Simplifier`] rewrites terms bottom-up: Boolean simplification,
//! constant folding (through the evaluator), flattening, and canonical
//! forms for comparisons and equalities.
//!
//! [`Preprocessor`] then removes constructs the theory solvers do not
//! handle directly: term-level `ite` over non-Boolean, non-bit-vector
//! sorts (ite lifting), `abs`, and `div`/`mod` by constants.

use crate::model::{eval_op, Value};
use crate::term::{Op, Sort, TermId, TermManager};
use sorrel_num::{Int, Rational};
use std::collections::HashMap;

pub fn is_value(tm: &TermManager, t: TermId) -> bool {
    matches!(
        tm.op(t),
        Op::True | Op::False | Op::IntConst(_) | Op::RealConst(_) | Op::BvConst(..)
    )
}

pub fn value_of(tm: &TermManager, t: TermId) -> Option<Value> {
    match tm.op(t) {
        Op::True => Some(Value::Bool(true)),
        Op::False => Some(Value::Bool(false)),
        Op::IntConst(v) => Some(Value::Num(Rational::from_int(v.clone()))),
        Op::RealConst(v) => Some(Value::Num(v.clone())),
        Op::BvConst(v, w) => Some(Value::Bv(v.clone(), *w)),
        _ => None,
    }
}

/// Converts a value back into a constant term (for Bool, arithmetic and
/// bit-vector sorts).
pub fn value_to_term(tm: &mut TermManager, v: &Value, sort: &Sort) -> Option<TermId> {
    Some(match v {
        Value::Bool(b) => tm.mk_bool(*b),
        Value::Num(r) => {
            if *sort == Sort::Int {
                tm.mk_int(r.numer().clone())
            } else {
                tm.mk_real(r.clone())
            }
        }
        Value::Bv(x, w) => tm.mk_bv(x.clone(), *w),
        _ => return None,
    })
}

#[derive(Default)]
pub struct Simplifier {
    memo: HashMap<TermId, TermId>,
}

impl Simplifier {
    pub fn new() -> Simplifier {
        Simplifier::default()
    }

    pub fn simplify(&mut self, tm: &mut TermManager, root: TermId) -> TermId {
        // Iterative post-order traversal.
        let mut stack = vec![(root, false)];
        while let Some((t, expanded)) = stack.pop() {
            if self.memo.contains_key(&t) {
                continue;
            }
            if tm.args(t).is_empty() {
                self.memo.insert(t, t);
                continue;
            }
            if !expanded {
                stack.push((t, true));
                for &a in tm.args(t).iter().rev() {
                    if !self.memo.contains_key(&a) {
                        stack.push((a, false));
                    }
                }
                continue;
            }
            let args: Vec<TermId> = tm.args(t).iter().map(|a| self.memo[a]).collect();
            let op = tm.op(t).clone();
            let r = self.rewrite(tm, op, args);
            self.memo.insert(t, r);
        }
        self.memo[&root]
    }

    fn rewrite(&mut self, tm: &mut TermManager, op: Op, args: Vec<TermId>) -> TermId {
        // Constant folding for interpreted operators.
        let foldable = !matches!(op, Op::Uf(_) | Op::Select | Op::Store) && !args.is_empty();
        if foldable && args.iter().all(|&a| is_value(tm, a)) {
            let vals: Vec<Value> = args.iter().map(|&a| value_of(tm, a).unwrap()).collect();
            let t = tm.mk(op.clone(), args.clone()).unwrap();
            let sort = tm.sort(t).clone();
            if let Ok(v) = eval_op(&op, &vals, &sort) {
                if let Some(c) = value_to_term(tm, &v, &sort) {
                    return c;
                }
            }
            return t;
        }
        let (tt, ff) = (tm.tru(), tm.fls());
        match op {
            Op::Not => {
                let a = args[0];
                match tm.op(a) {
                    Op::Not => tm.args(a)[0],
                    _ => tm.mk_not(a),
                }
            }
            Op::And | Op::Or => {
                let is_and = op == Op::And;
                let (unit, zero) = if is_and { (tt, ff) } else { (ff, tt) };
                let mut flat = Vec::new();
                let mut stack: Vec<TermId> = args.into_iter().rev().collect();
                while let Some(a) = stack.pop() {
                    if *tm.op(a) == op {
                        for &b in tm.args(a).iter().rev() {
                            stack.push(b);
                        }
                    } else if a == zero {
                        return zero;
                    } else if a != unit {
                        flat.push(a);
                    }
                }
                flat.sort();
                flat.dedup();
                for &a in &flat {
                    if let Op::Not = tm.op(a) {
                        if flat.binary_search(&tm.args(a)[0]).is_ok() {
                            return zero;
                        }
                    }
                }
                if is_and {
                    tm.mk_and(flat)
                } else {
                    tm.mk_or(flat)
                }
            }
            Op::Implies => {
                let n = args.len();
                let mut ors: Vec<TermId> = Vec::with_capacity(n);
                for &a in &args[..n - 1] {
                    ors.push(self.rewrite_not(tm, a));
                }
                ors.push(args[n - 1]);
                self.rewrite(tm, Op::Or, ors)
            }
            Op::Xor => {
                let mut acc = args[0];
                for &b in &args[1..] {
                    let e = self.rewrite(tm, Op::Eq, vec![acc, b]);
                    acc = self.rewrite_not(tm, e);
                }
                acc
            }
            Op::Ite => {
                let (c, a, b) = (args[0], args[1], args[2]);
                if c == tt {
                    return a;
                }
                if c == ff {
                    return b;
                }
                if a == b {
                    return a;
                }
                if let Op::Not = tm.op(c) {
                    let c2 = tm.args(c)[0];
                    return self.rewrite(tm, Op::Ite, vec![c2, b, a]);
                }
                if *tm.sort(a) == Sort::Bool {
                    let nc = self.rewrite_not(tm, c);
                    if a == tt {
                        return self.rewrite(tm, Op::Or, vec![c, b]);
                    }
                    if a == ff {
                        return self.rewrite(tm, Op::And, vec![nc, b]);
                    }
                    if b == tt {
                        return self.rewrite(tm, Op::Or, vec![nc, a]);
                    }
                    if b == ff {
                        return self.rewrite(tm, Op::And, vec![c, a]);
                    }
                }
                tm.mk_ite(c, a, b)
            }
            Op::Eq => {
                if args.len() > 2 {
                    let parts: Vec<TermId> = args
                        .windows(2)
                        .map(|w| self.rewrite(tm, Op::Eq, vec![w[0], w[1]]))
                        .collect();
                    return self.rewrite(tm, Op::And, parts);
                }
                let (mut a, mut b) = (args[0], args[1]);
                if a == b {
                    return tt;
                }
                if is_value(tm, a) && is_value(tm, b) {
                    return ff;
                }
                if *tm.sort(a) == Sort::Bool {
                    for (x, y) in [(a, b), (b, a)] {
                        if x == tt {
                            return y;
                        }
                        if x == ff {
                            return self.rewrite_not(tm, y);
                        }
                    }
                    if let Op::Not = tm.op(a) {
                        if tm.args(a)[0] == b {
                            return ff;
                        }
                    }
                    if let Op::Not = tm.op(b) {
                        if tm.args(b)[0] == a {
                            return ff;
                        }
                    }
                }
                if a > b {
                    std::mem::swap(&mut a, &mut b);
                }
                tm.mk_eq(a, b)
            }
            Op::Distinct => {
                if *tm.sort(args[0]) == Sort::Bool && args.len() > 2 {
                    return ff;
                }
                let mut parts = Vec::new();
                for i in 0..args.len() {
                    for j in i + 1..args.len() {
                        let e = self.rewrite(tm, Op::Eq, vec![args[i], args[j]]);
                        parts.push(self.rewrite_not(tm, e));
                    }
                }
                self.rewrite(tm, Op::And, parts)
            }
            Op::Ge => self.rewrite(tm, Op::Le, vec![args[1], args[0]]),
            Op::Gt => self.rewrite(tm, Op::Lt, vec![args[1], args[0]]),
            Op::Le | Op::Lt if args[0] == args[1] => tm.mk_bool(op == Op::Le),
            Op::Add | Op::Mul => {
                let is_add = op == Op::Add;
                let sort = tm.sort(args[0]).clone();
                let mut acc = if is_add {
                    Rational::zero()
                } else {
                    Rational::one()
                };
                let mut rest = Vec::new();
                let mut stack: Vec<TermId> = args.into_iter().rev().collect();
                while let Some(a) = stack.pop() {
                    if *tm.op(a) == op {
                        for &b in tm.args(a).iter().rev() {
                            stack.push(b);
                        }
                        continue;
                    }
                    match value_of(tm, a) {
                        Some(Value::Num(r)) => {
                            acc = if is_add { &acc + &r } else { &acc * &r };
                        }
                        _ => rest.push(a),
                    }
                }
                if !is_add && acc.is_zero() {
                    return tm.mk_num(acc, &sort);
                }
                let neutral = if is_add { acc.is_zero() } else { acc.is_one() };
                if !neutral || rest.is_empty() {
                    let c = tm.mk_num(acc, &sort);
                    if is_add {
                        rest.push(c);
                    } else {
                        rest.insert(0, c);
                    }
                }
                if rest.len() == 1 {
                    rest[0]
                } else {
                    tm.mk(op, rest).unwrap()
                }
            }
            Op::Neg => match tm.op(args[0]) {
                Op::Neg => tm.args(args[0])[0],
                _ => tm.mk(Op::Neg, args).unwrap(),
            },
            Op::Sub if args.len() == 1 => self.rewrite(tm, Op::Neg, args),
            Op::BvNot => match tm.op(args[0]) {
                Op::BvNot => tm.args(args[0])[0],
                _ => tm.mk(Op::BvNot, args).unwrap(),
            },
            Op::BvUgt => self.rewrite(tm, Op::BvUlt, vec![args[1], args[0]]),
            Op::BvUge => self.rewrite(tm, Op::BvUle, vec![args[1], args[0]]),
            Op::BvSgt => self.rewrite(tm, Op::BvSlt, vec![args[1], args[0]]),
            Op::BvSge => self.rewrite(tm, Op::BvSle, vec![args[1], args[0]]),
            Op::BvUlt | Op::BvSlt if args[0] == args[1] => ff,
            Op::BvUle | Op::BvSle if args[0] == args[1] => tt,
            Op::Extract(i, j) => {
                let w = tm.sort(args[0]).bv_width().unwrap();
                if j == 0 && i + 1 == w {
                    args[0]
                } else {
                    tm.mk(Op::Extract(i, j), args).unwrap()
                }
            }
            op => tm.mk(op, args).unwrap(),
        }
    }

    fn rewrite_not(&mut self, tm: &mut TermManager, a: TermId) -> TermId {
        if a == tm.tru() {
            return tm.fls();
        }
        if a == tm.fls() {
            return tm.tru();
        }
        self.rewrite(tm, Op::Not, vec![a])
    }
}

/// Removes term-level ite, abs, and div/mod by constants. New
/// definitional assertions are collected in `extra`.
#[derive(Default)]
pub struct Preprocessor {
    memo: HashMap<TermId, TermId>,
    divmod: HashMap<(TermId, Int), (TermId, TermId)>,
    pub extra: Vec<TermId>,
}

impl Preprocessor {
    pub fn new() -> Preprocessor {
        Preprocessor::default()
    }

    pub fn run(&mut self, tm: &mut TermManager, root: TermId) -> Result<TermId, String> {
        let mut stack = vec![(root, false)];
        while let Some((t, expanded)) = stack.pop() {
            if self.memo.contains_key(&t) {
                continue;
            }
            if tm.args(t).is_empty() {
                self.memo.insert(t, t);
                continue;
            }
            if !expanded {
                stack.push((t, true));
                for &a in tm.args(t).iter().rev() {
                    if !self.memo.contains_key(&a) {
                        stack.push((a, false));
                    }
                }
                continue;
            }
            let args: Vec<TermId> = tm.args(t).iter().map(|a| self.memo[a]).collect();
            let op = tm.op(t).clone();
            let r = self.transform(tm, op, args)?;
            self.memo.insert(t, r);
        }
        Ok(self.memo[&root])
    }

    fn transform(
        &mut self,
        tm: &mut TermManager,
        op: Op,
        args: Vec<TermId>,
    ) -> Result<TermId, String> {
        match op {
            Op::Ite => {
                let sort = tm.sort(args[1]).clone();
                if matches!(sort, Sort::Bool | Sort::BitVec(_)) {
                    return Ok(tm.mk_ite(args[0], args[1], args[2]));
                }
                let k = tm.fresh_const("ite", sort);
                let e1 = tm.mk_eq(k, args[1]);
                let e2 = tm.mk_eq(k, args[2]);
                let def = tm.mk_ite(args[0], e1, e2);
                self.extra.push(def);
                Ok(k)
            }
            Op::Abs => {
                let x = args[0];
                let zero = tm.mk_int(Int::zero());
                let c = tm.mk(Op::Le, vec![zero, x])?;
                let nx = tm.mk(Op::Neg, vec![x])?;
                self.transform(tm, Op::Ite, vec![c, x, nx])
            }
            Op::IntDiv | Op::Mod => {
                let (x, d) = (args[0], args[1]);
                let k = match tm.op(d) {
                    Op::IntConst(k) if !k.is_zero() => k.clone(),
                    Op::IntConst(_) => {
                        return Err("unsupported: integer division by zero".into());
                    }
                    _ => return Err("unsupported: div/mod by a non-constant".into()),
                };
                let (q, r) = match self.divmod.get(&(x, k.clone())) {
                    Some(&qr) => qr,
                    None => {
                        let q = tm.fresh_const("div", Sort::Int);
                        let r = tm.fresh_const("mod", Sort::Int);
                        let kq = tm.mk(Op::Mul, vec![d, q])?;
                        let sum = tm.mk(Op::Add, vec![kq, r])?;
                        let def = tm.mk_eq(x, sum);
                        let zero = tm.mk_int(Int::zero());
                        let lo = tm.mk(Op::Le, vec![zero, r])?;
                        let bound = tm.mk_int(k.abs() - Int::one());
                        let hi = tm.mk(Op::Le, vec![r, bound])?;
                        self.extra.extend([def, lo, hi]);
                        self.divmod.insert((x, k), (q, r));
                        (q, r)
                    }
                };
                Ok(if op == Op::IntDiv { q } else { r })
            }
            Op::Div => {
                for &d in &args[1..] {
                    match tm.op(d) {
                        Op::RealConst(v) if !v.is_zero() => {}
                        Op::RealConst(_) => return Err("unsupported: division by zero".into()),
                        _ => return Err("unsupported: division by a non-constant".into()),
                    }
                }
                Ok(tm.mk(Op::Div, args)?)
            }
            op => Ok(tm.mk(op, args)?),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn setup() -> (TermManager, TermId, TermId, TermId) {
        let mut tm = TermManager::new();
        let p = tm.declare_fun("p", vec![], Sort::Bool);
        let q = tm.declare_fun("q", vec![], Sort::Bool);
        let x = tm.declare_fun("x", vec![], Sort::Int);
        let (p, q, x) = (tm.mk_const(p), tm.mk_const(q), tm.mk_const(x));
        (tm, p, q, x)
    }

    #[test]
    fn boolean_rules() {
        let (mut tm, p, q, _) = setup();
        let mut s = Simplifier::new();
        let np = tm.mk_not(p);
        let a = tm.mk(Op::And, vec![p, q, np]).unwrap();
        assert_eq!(s.simplify(&mut tm, a), tm.fls());
        let t = tm.tru();
        let o = tm.mk(Op::Or, vec![p, t]).unwrap();
        assert_eq!(s.simplify(&mut tm, o), tm.tru());
        let nn = tm.mk_not(np);
        assert_eq!(s.simplify(&mut tm, nn), p);
        let ite = tm.mk_ite(p, t, q);
        let r = s.simplify(&mut tm, ite);
        assert_eq!(tm.display(r), "(or p q)");
    }

    #[test]
    fn constant_folding() {
        let (mut tm, _, _, x) = setup();
        let mut s = Simplifier::new();
        let two = tm.mk_int(Int::from(2));
        let three = tm.mk_int(Int::from(3));
        let sum = tm.mk(Op::Add, vec![two, x, three]).unwrap();
        let r = s.simplify(&mut tm, sum);
        assert_eq!(tm.display(r), "(+ x 5)");
        let lt = tm.mk(Op::Lt, vec![three, two]).unwrap();
        assert_eq!(s.simplify(&mut tm, lt), tm.fls());
        let a = tm.mk_bv(Int::from(200), 8);
        let b = tm.mk_bv(Int::from(100), 8);
        let add = tm.mk(Op::BvAdd, vec![a, b]).unwrap();
        let r = s.simplify(&mut tm, add);
        assert_eq!(tm.display(r), "#x2c");
    }

    #[test]
    fn ite_lifting_and_divmod() {
        let (mut tm, p, _, x) = setup();
        let one = tm.mk_int(Int::one());
        let ite = tm.mk_ite(p, x, one);
        let three = tm.mk_int(Int::from(3));
        let m = tm.mk(Op::Mod, vec![ite, three]).unwrap();
        let e = tm.mk_eq(m, one);
        let mut pp = Preprocessor::new();
        let r = pp.run(&mut tm, e).unwrap();
        assert_ne!(r, e);
        assert_eq!(pp.extra.len(), 4);
        let bad = tm.mk(Op::Mod, vec![x, x]).unwrap();
        assert!(Preprocessor::new().run(&mut tm, bad).is_err());
    }
}
