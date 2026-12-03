//! Values, models, and a term evaluator.
//!
//! The evaluator implements the SMT-LIB semantics of every operator
//! directly on values. It is used for constant folding during
//! simplification and, independently of the solver, to check that a
//! produced model satisfies every assertion.

use crate::term::{fmt_bv, fmt_int, fmt_real, quote_symbol, FunId, Op, Sort, TermId, TermManager};
use sorrel_num::{Int, Rational};
use std::collections::HashMap;
use std::fmt::Write as _;
use std::rc::Rc;

#[derive(Clone, PartialEq, Eq, Hash, Debug)]
pub enum Value {
    Bool(bool),
    /// Int or Real value; the sort decides how it is printed.
    Num(Rational),
    /// Bit-vector value in `[0, 2^width)`.
    Bv(Int, u32),
    /// The `i`-th element of an uninterpreted sort.
    Uninterp(Rc<str>, u32),
    Array(Rc<ArrayValue>),
}

/// A finite array value: a default plus a list of distinct-key updates,
/// kept in a canonical order so that equal arrays compare equal.
#[derive(Clone, PartialEq, Eq, Hash, Debug)]
pub struct ArrayValue {
    pub default: Value,
    pub entries: Vec<(Value, Value)>,
}

impl ArrayValue {
    pub fn new(default: Value, entries: Vec<(Value, Value)>) -> ArrayValue {
        let mut map: Vec<(Value, Value)> = Vec::new();
        for (k, v) in entries {
            if let Some(e) = map.iter_mut().find(|e| e.0 == k) {
                e.1 = v;
            } else {
                map.push((k, v));
            }
        }
        map.retain(|(_, v)| *v != default);
        map.sort_by_key(|e| format!("{:?}", e.0));
        ArrayValue {
            default,
            entries: map,
        }
    }

    pub fn select(&self, k: &Value) -> Value {
        for (key, v) in &self.entries {
            if key == k {
                return v.clone();
            }
        }
        self.default.clone()
    }

    pub fn store(&self, k: Value, v: Value) -> ArrayValue {
        let mut e = self.entries.clone();
        e.push((k, v));
        ArrayValue::new(self.default.clone(), e)
    }
}

impl Value {
    pub fn as_bool(&self) -> Option<bool> {
        match self {
            Value::Bool(b) => Some(*b),
            _ => None,
        }
    }

    pub fn default_for(sort: &Sort) -> Value {
        match sort {
            Sort::Bool => Value::Bool(false),
            Sort::Int | Sort::Real => Value::Num(Rational::zero()),
            Sort::BitVec(w) => Value::Bv(Int::zero(), *w),
            Sort::Uninterpreted(n) => Value::Uninterp(n.clone(), 0),
            Sort::Array(p) => {
                Value::Array(Rc::new(ArrayValue::new(Value::default_for(&p.1), vec![])))
            }
        }
    }

    /// SMT-LIB text of the value at the given sort.
    pub fn to_smtlib(&self, sort: &Sort) -> String {
        match (self, sort) {
            (Value::Bool(b), _) => b.to_string(),
            (Value::Num(r), Sort::Int) => fmt_int(r.numer()),
            (Value::Num(r), _) => fmt_real(r),
            (Value::Bv(v, w), _) => fmt_bv(v, *w),
            (Value::Uninterp(n, i), _) => format!("{}!val!{}", n, i),
            (Value::Array(a), Sort::Array(p)) => {
                let mut s = format!("((as const {}) {})", sort, a.default.to_smtlib(&p.1));
                for (k, v) in &a.entries {
                    s = format!("(store {} {} {})", s, k.to_smtlib(&p.0), v.to_smtlib(&p.1));
                }
                s
            }
            (Value::Array(_), _) => "<array>".into(),
        }
    }
}

fn num(v: &Value) -> Result<&Rational, String> {
    match v {
        Value::Num(r) => Ok(r),
        _ => Err("expected a number".into()),
    }
}

fn bv(v: &Value) -> Result<(&Int, u32), String> {
    match v {
        Value::Bv(x, w) => Ok((x, *w)),
        _ => Err("expected a bit-vector".into()),
    }
}

fn boolean(v: &Value) -> Result<bool, String> {
    v.as_bool().ok_or_else(|| "expected a Bool".to_string())
}

fn modw(x: Int, w: u32) -> Int {
    x.divrem_euclid(&Int::pow2(w as usize)).1
}

fn bvv(x: Int, w: u32) -> Value {
    Value::Bv(modw(x, w), w)
}

fn msb(x: &Int, w: u32) -> bool {
    x.bit(w as usize - 1)
}

fn bv_neg(x: &Int, w: u32) -> Int {
    modw(-x, w)
}

fn bv_udiv(a: &Int, b: &Int, w: u32) -> Int {
    if b.is_zero() {
        Int::pow2(w as usize) - Int::one()
    } else {
        a.divrem_trunc(b).0
    }
}

fn bv_urem(a: &Int, b: &Int) -> Int {
    if b.is_zero() {
        a.clone()
    } else {
        a.divrem_trunc(b).1
    }
}

fn bitwise(a: &Int, b: &Int, w: u32, f: impl Fn(bool, bool) -> bool) -> Int {
    let bits: Vec<bool> = (0..w as usize).map(|i| f(a.bit(i), b.bit(i))).collect();
    Int::from_bits(&bits)
}

fn shift_amount(b: &Int, w: u32) -> Option<usize> {
    if *b >= Int::from(w as i64) {
        None
    } else {
        Some(b.to_i64().unwrap() as usize)
    }
}

/// Applies an interpreted operator to argument values.
pub fn eval_op(op: &Op, args: &[Value], _sort: &Sort) -> Result<Value, String> {
    let a = |i: usize| &args[i];
    Ok(match op {
        Op::True => Value::Bool(true),
        Op::False => Value::Bool(false),
        Op::Not => Value::Bool(!boolean(a(0))?),
        Op::And => {
            let mut r = true;
            for x in args {
                r &= boolean(x)?;
            }
            Value::Bool(r)
        }
        Op::Or => {
            let mut r = false;
            for x in args {
                r |= boolean(x)?;
            }
            Value::Bool(r)
        }
        Op::Xor => {
            let mut r = false;
            for x in args {
                r ^= boolean(x)?;
            }
            Value::Bool(r)
        }
        Op::Implies => {
            // Right associative: a => (b => c)
            let mut r = boolean(&args[args.len() - 1])?;
            for x in args[..args.len() - 1].iter().rev() {
                r = !boolean(x)? || r;
            }
            Value::Bool(r)
        }
        Op::Ite => {
            if boolean(a(0))? {
                a(1).clone()
            } else {
                a(2).clone()
            }
        }
        Op::Eq => Value::Bool(args.windows(2).all(|w| w[0] == w[1])),
        Op::Distinct => {
            for i in 0..args.len() {
                for j in i + 1..args.len() {
                    if args[i] == args[j] {
                        return Ok(Value::Bool(false));
                    }
                }
            }
            Value::Bool(true)
        }
        Op::IntConst(v) => Value::Num(Rational::from_int(v.clone())),
        Op::RealConst(v) => Value::Num(v.clone()),
        Op::BvConst(v, w) => Value::Bv(v.clone(), *w),
        Op::Add => {
            let mut r = Rational::zero();
            for x in args {
                r = &r + num(x)?;
            }
            Value::Num(r)
        }
        Op::Sub => {
            if args.len() == 1 {
                Value::Num(-num(a(0))?.clone())
            } else {
                let mut r = num(a(0))?.clone();
                for x in &args[1..] {
                    r = &r - num(x)?;
                }
                Value::Num(r)
            }
        }
        Op::Neg => Value::Num(-num(a(0))?.clone()),
        Op::Mul => {
            let mut r = Rational::one();
            for x in args {
                r = &r * num(x)?;
            }
            Value::Num(r)
        }
        Op::Div => {
            let mut r = num(a(0))?.clone();
            for x in &args[1..] {
                let d = num(x)?;
                if d.is_zero() {
                    return Err("division by zero".into());
                }
                r = &r / d;
            }
            Value::Num(r)
        }
        Op::IntDiv | Op::Mod => {
            let x = num(a(0))?.numer().clone();
            let y = num(a(1))?.numer().clone();
            if y.is_zero() {
                return Err("integer division by zero".into());
            }
            let (q, r) = x.divrem_euclid(&y);
            Value::Num(Rational::from_int(if *op == Op::IntDiv { q } else { r }))
        }
        Op::Abs => Value::Num(num(a(0))?.abs()),
        Op::Le => Value::Bool(num(a(0))? <= num(a(1))?),
        Op::Lt => Value::Bool(num(a(0))? < num(a(1))?),
        Op::Ge => Value::Bool(num(a(0))? >= num(a(1))?),
        Op::Gt => Value::Bool(num(a(0))? > num(a(1))?),
        Op::ToReal => a(0).clone(),
        Op::BvNot => {
            let (x, w) = bv(a(0))?;
            Value::Bv(bitwise(x, x, w, |p, _| !p), w)
        }
        Op::BvAnd | Op::BvOr | Op::BvXor | Op::BvNand | Op::BvNor | Op::BvXnor => {
            let (x, w) = bv(a(0))?;
            let (y, _) = bv(a(1))?;
            let f: fn(bool, bool) -> bool = match op {
                Op::BvAnd => |p, q| p & q,
                Op::BvOr => |p, q| p | q,
                Op::BvXor => |p, q| p ^ q,
                Op::BvNand => |p, q| !(p & q),
                Op::BvNor => |p, q| !(p | q),
                _ => |p, q| p == q,
            };
            Value::Bv(bitwise(x, y, w, f), w)
        }
        Op::BvNeg => {
            let (x, w) = bv(a(0))?;
            Value::Bv(bv_neg(x, w), w)
        }
        Op::BvAdd | Op::BvSub | Op::BvMul => {
            let (x, w) = bv(a(0))?;
            let (y, _) = bv(a(1))?;
            let r = match op {
                Op::BvAdd => x + y,
                Op::BvSub => x - y,
                _ => x * y,
            };
            bvv(r, w)
        }
        Op::BvUdiv => {
            let (x, w) = bv(a(0))?;
            let (y, _) = bv(a(1))?;
            Value::Bv(bv_udiv(x, y, w), w)
        }
        Op::BvUrem => {
            let (x, w) = bv(a(0))?;
            let (y, _) = bv(a(1))?;
            Value::Bv(bv_urem(x, y), w)
        }
        Op::BvSdiv | Op::BvSrem | Op::BvSmod => {
            let (s, w) = bv(a(0))?;
            let (t, _) = bv(a(1))?;
            let (ms, mt) = (msb(s, w), msb(t, w));
            let abs_s = if ms { bv_neg(s, w) } else { s.clone() };
            let abs_t = if mt { bv_neg(t, w) } else { t.clone() };
            let r = match op {
                Op::BvSdiv => {
                    let q = bv_udiv(&abs_s, &abs_t, w);
                    if ms != mt {
                        bv_neg(&q, w)
                    } else {
                        q
                    }
                }
                Op::BvSrem => {
                    let r = bv_urem(&abs_s, &abs_t);
                    if ms {
                        bv_neg(&r, w)
                    } else {
                        r
                    }
                }
                _ => {
                    let u = bv_urem(&abs_s, &abs_t);
                    if u.is_zero() || (!ms && !mt) {
                        u
                    } else if ms && !mt {
                        modw(bv_neg(&u, w) + t, w)
                    } else if !ms && mt {
                        modw(u + t, w)
                    } else {
                        bv_neg(&u, w)
                    }
                }
            };
            Value::Bv(r, w)
        }
        Op::BvShl | Op::BvLshr | Op::BvAshr => {
            let (x, w) = bv(a(0))?;
            let (y, _) = bv(a(1))?;
            let sign = msb(x, w);
            let r = match (op, shift_amount(y, w)) {
                (Op::BvShl, Some(k)) => modw(x.shl(k), w),
                (Op::BvShl, None) => Int::zero(),
                (Op::BvLshr, Some(k)) => x.shr(k),
                (Op::BvLshr, None) => Int::zero(),
                (_, k) => {
                    let k = k.unwrap_or(w as usize);
                    let bits: Vec<bool> = (0..w as usize)
                        .map(|i| {
                            if i + k < w as usize {
                                x.bit(i + k)
                            } else {
                                sign
                            }
                        })
                        .collect();
                    Int::from_bits(&bits)
                }
            };
            Value::Bv(r, w)
        }
        Op::BvUlt | Op::BvUle | Op::BvUgt | Op::BvUge => {
            let (x, _) = bv(a(0))?;
            let (y, _) = bv(a(1))?;
            Value::Bool(match op {
                Op::BvUlt => x < y,
                Op::BvUle => x <= y,
                Op::BvUgt => x > y,
                _ => x >= y,
            })
        }
        Op::BvSlt | Op::BvSle | Op::BvSgt | Op::BvSge => {
            let (x, w) = bv(a(0))?;
            let (y, _) = bv(a(1))?;
            let signed = |v: &Int| {
                if msb(v, w) {
                    v - Int::pow2(w as usize)
                } else {
                    v.clone()
                }
            };
            let (sx, sy) = (signed(x), signed(y));
            Value::Bool(match op {
                Op::BvSlt => sx < sy,
                Op::BvSle => sx <= sy,
                Op::BvSgt => sx > sy,
                _ => sx >= sy,
            })
        }
        Op::BvComp => {
            let (x, _) = bv(a(0))?;
            let (y, _) = bv(a(1))?;
            Value::Bv(if x == y { Int::one() } else { Int::zero() }, 1)
        }
        Op::Concat => {
            let (x, wx) = bv(a(0))?;
            let (y, wy) = bv(a(1))?;
            Value::Bv(x.shl(wy as usize) + y, wx + wy)
        }
        Op::Extract(i, j) => {
            let (x, _) = bv(a(0))?;
            bvv(x.shr(*j as usize), i - j + 1)
        }
        Op::ZeroExtend(k) => {
            let (x, w) = bv(a(0))?;
            Value::Bv(x.clone(), w + k)
        }
        Op::SignExtend(k) => {
            let (x, w) = bv(a(0))?;
            let ext = if msb(x, w) {
                (Int::pow2(*k as usize) - Int::one()).shl(w as usize)
            } else {
                Int::zero()
            };
            Value::Bv(x + ext, w + k)
        }
        Op::RotateLeft(k) | Op::RotateRight(k) => {
            let (x, w) = bv(a(0))?;
            let k = (*k % w) as usize;
            let wu = w as usize;
            let bits: Vec<bool> = (0..wu)
                .map(|i| match op {
                    Op::RotateLeft(_) => x.bit((i + wu - k) % wu),
                    _ => x.bit((i + k) % wu),
                })
                .collect();
            Value::Bv(Int::from_bits(&bits), w)
        }
        Op::Repeat(k) => {
            let (x, w) = bv(a(0))?;
            let mut r = Int::zero();
            for _ in 0..*k {
                r = r.shl(w as usize) + x;
            }
            Value::Bv(r, w * k)
        }
        Op::Select => match a(0) {
            Value::Array(arr) => arr.select(a(1)),
            _ => return Err("select on a non-array".into()),
        },
        Op::Store => match a(0) {
            Value::Array(arr) => Value::Array(Rc::new(arr.store(a(1).clone(), a(2).clone()))),
            _ => return Err("store on a non-array".into()),
        },
        Op::Uf(_) => return Err("uninterpreted function in eval_op".into()),
    })
}

/// Interpretation of a function symbol of positive arity.
#[derive(Clone, Debug)]
pub struct FunInterp {
    pub entries: Vec<(Vec<Value>, Value)>,
    pub default: Value,
}

impl FunInterp {
    pub fn apply(&self, args: &[Value]) -> Value {
        for (k, v) in &self.entries {
            if k.as_slice() == args {
                return v.clone();
            }
        }
        self.default.clone()
    }
}

#[derive(Clone, Debug, Default)]
pub struct Model {
    pub consts: HashMap<FunId, Value>,
    pub funs: HashMap<FunId, FunInterp>,
}

impl Model {
    /// Evaluates a term. Unassigned symbols take the default of their sort.
    pub fn eval(&self, tm: &TermManager, t: TermId) -> Result<Value, String> {
        let mut memo = HashMap::new();
        self.eval_memo(tm, t, &mut memo)
    }

    pub fn eval_memo(
        &self,
        tm: &TermManager,
        t: TermId,
        memo: &mut HashMap<TermId, Value>,
    ) -> Result<Value, String> {
        if let Some(v) = memo.get(&t) {
            return Ok(v.clone());
        }
        let d = tm.data(t);
        let v = match &d.op {
            Op::Ite => {
                let c = self.eval_memo(tm, d.args[0], memo)?;
                if boolean(&c)? {
                    self.eval_memo(tm, d.args[1], memo)?
                } else {
                    self.eval_memo(tm, d.args[2], memo)?
                }
            }
            Op::Uf(f) => {
                let mut args = Vec::with_capacity(d.args.len());
                for &a in &d.args {
                    args.push(self.eval_memo(tm, a, memo)?);
                }
                if args.is_empty() {
                    self.consts
                        .get(f)
                        .cloned()
                        .unwrap_or_else(|| Value::default_for(&d.sort))
                } else {
                    match self.funs.get(f) {
                        Some(fi) => fi.apply(&args),
                        None => Value::default_for(&d.sort),
                    }
                }
            }
            op => {
                let mut args = Vec::with_capacity(d.args.len());
                for &a in &d.args {
                    args.push(self.eval_memo(tm, a, memo)?);
                }
                eval_op(op, &args, &d.sort)?
            }
        };
        memo.insert(t, v.clone());
        Ok(v)
    }

    /// Renders the model for `get-model`, listing user symbols only.
    pub fn to_smtlib(&self, tm: &TermManager) -> String {
        let mut out = String::from("(\n");
        let mut ids: Vec<FunId> = self
            .consts
            .keys()
            .chain(self.funs.keys())
            .copied()
            .collect();
        ids.sort();
        ids.dedup();
        for f in ids {
            let d = tm.fun(f);
            if d.internal {
                continue;
            }
            if d.args.is_empty() {
                let v = &self.consts[&f];
                let _ = writeln!(
                    out,
                    "  (define-fun {} () {} {})",
                    quote_symbol(&d.name),
                    d.ret,
                    v.to_smtlib(&d.ret)
                );
            } else if let Some(fi) = self.funs.get(&f) {
                let params: Vec<String> = d
                    .args
                    .iter()
                    .enumerate()
                    .map(|(i, s)| format!("(x!{} {})", i, s))
                    .collect();
                let mut body = fi.default.to_smtlib(&d.ret);
                for (k, v) in fi.entries.iter().rev() {
                    let conds: Vec<String> = k
                        .iter()
                        .enumerate()
                        .map(|(i, a)| format!("(= x!{} {})", i, a.to_smtlib(&d.args[i])))
                        .collect();
                    let cond = if conds.len() == 1 {
                        conds[0].clone()
                    } else {
                        format!("(and {})", conds.join(" "))
                    };
                    body = format!("(ite {} {} {})", cond, v.to_smtlib(&d.ret), body);
                }
                let _ = writeln!(
                    out,
                    "  (define-fun {} ({}) {} {})",
                    quote_symbol(&d.name),
                    params.join(" "),
                    d.ret,
                    body
                );
            }
        }
        out.push(')');
        out
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn bvval(x: i64, w: u32) -> Value {
        bvv(Int::from(x), w)
    }

    fn run(op: Op, args: &[Value], w: u32) -> Value {
        eval_op(&op, args, &Sort::BitVec(w)).unwrap()
    }

    #[test]
    fn bitvector_semantics() {
        assert_eq!(
            run(Op::BvAdd, &[bvval(250, 8), bvval(10, 8)], 8),
            bvval(4, 8)
        );
        assert_eq!(
            run(Op::BvUdiv, &[bvval(7, 4), bvval(0, 4)], 4),
            bvval(15, 4)
        );
        assert_eq!(run(Op::BvUrem, &[bvval(7, 4), bvval(0, 4)], 4), bvval(7, 4));
        // -7 sdiv 2 = -3 ; -7 srem 2 = -1 ; -7 smod 2 = 1
        assert_eq!(
            run(Op::BvSdiv, &[bvval(-7, 8), bvval(2, 8)], 8),
            bvval(-3, 8)
        );
        assert_eq!(
            run(Op::BvSrem, &[bvval(-7, 8), bvval(2, 8)], 8),
            bvval(-1, 8)
        );
        assert_eq!(
            run(Op::BvSmod, &[bvval(-7, 8), bvval(2, 8)], 8),
            bvval(1, 8)
        );
        assert_eq!(
            run(Op::BvSmod, &[bvval(7, 8), bvval(-2, 8)], 8),
            bvval(-1, 8)
        );
        assert_eq!(
            run(Op::BvAshr, &[bvval(-8, 8), bvval(2, 8)], 8),
            bvval(-2, 8)
        );
        assert_eq!(
            run(Op::BvAshr, &[bvval(-8, 8), bvval(20, 8)], 8),
            bvval(-1, 8)
        );
        assert_eq!(run(Op::BvShl, &[bvval(3, 4), bvval(3, 4)], 4), bvval(8, 4));
        assert_eq!(
            run(Op::BvLshr, &[bvval(12, 4), bvval(2, 4)], 4),
            bvval(3, 4)
        );
        assert_eq!(run(Op::Concat, &[bvval(1, 2), bvval(1, 3)], 5), bvval(9, 5));
        assert_eq!(run(Op::Extract(3, 2), &[bvval(12, 4)], 2), bvval(3, 2));
        assert_eq!(run(Op::SignExtend(4), &[bvval(-2, 4)], 8), bvval(-2, 8));
        assert_eq!(run(Op::RotateLeft(1), &[bvval(9, 4)], 4), bvval(3, 4));
        assert_eq!(run(Op::RotateRight(1), &[bvval(9, 4)], 4), bvval(12, 4));
        assert_eq!(run(Op::Repeat(2), &[bvval(2, 2)], 4), bvval(10, 4));
        assert_eq!(
            eval_op(&Op::BvSlt, &[bvval(-1, 4), bvval(0, 4)], &Sort::Bool).unwrap(),
            Value::Bool(true)
        );
    }

    #[test]
    fn arithmetic_semantics() {
        let n = |x: i64| Value::Num(Rational::from_i64(x));
        assert_eq!(
            eval_op(&Op::IntDiv, &[n(-7), n(2)], &Sort::Int).unwrap(),
            n(-4)
        );
        assert_eq!(eval_op(&Op::Mod, &[n(-7), n(2)], &Sort::Int).unwrap(), n(1));
        assert_eq!(
            eval_op(&Op::IntDiv, &[n(7), n(-2)], &Sort::Int).unwrap(),
            n(-3)
        );
        assert!(eval_op(&Op::Mod, &[n(1), n(0)], &Sort::Int).is_err());
        assert_eq!(
            eval_op(
                &Op::Implies,
                &[Value::Bool(true), Value::Bool(false)],
                &Sort::Bool
            )
            .unwrap(),
            Value::Bool(false)
        );
    }

    #[test]
    fn arrays_are_canonical() {
        let n = |x: i64| Value::Num(Rational::from_i64(x));
        let a = ArrayValue::new(n(0), vec![(n(1), n(5)), (n(2), n(0))]);
        let b = ArrayValue::new(n(0), vec![(n(1), n(7)), (n(1), n(5))]);
        assert_eq!(a, b);
        assert_eq!(a.select(&n(1)), n(5));
        assert_eq!(a.select(&n(3)), n(0));
    }
}
