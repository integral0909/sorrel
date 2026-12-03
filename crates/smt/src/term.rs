//! Sorts and hash-consed terms.
//!
//! Every term is stored once in a [`TermManager`]: building the same
//! operator over the same arguments twice returns the same [`TermId`].
//! Construction type-checks its arguments.

use sorrel_num::{Int, Rational};
use std::collections::HashMap;
use std::fmt;
use std::rc::Rc;

#[derive(Clone, PartialEq, Eq, Hash)]
pub enum Sort {
    Bool,
    Int,
    Real,
    BitVec(u32),
    Array(Rc<(Sort, Sort)>),
    Uninterpreted(Rc<str>),
}

impl Sort {
    pub fn array(index: Sort, elem: Sort) -> Sort {
        Sort::Array(Rc::new((index, elem)))
    }

    pub fn is_arith(&self) -> bool {
        matches!(self, Sort::Int | Sort::Real)
    }

    pub fn bv_width(&self) -> Option<u32> {
        match self {
            Sort::BitVec(w) => Some(*w),
            _ => None,
        }
    }
}

impl fmt::Display for Sort {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Sort::Bool => write!(f, "Bool"),
            Sort::Int => write!(f, "Int"),
            Sort::Real => write!(f, "Real"),
            Sort::BitVec(w) => write!(f, "(_ BitVec {})", w),
            Sort::Array(p) => write!(f, "(Array {} {})", p.0, p.1),
            Sort::Uninterpreted(n) => write!(f, "{}", n),
        }
    }
}

impl fmt::Debug for Sort {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{}", self)
    }
}

#[derive(Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord, Debug)]
pub struct TermId(pub u32);

impl TermId {
    pub fn index(self) -> usize {
        self.0 as usize
    }
}

#[derive(Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord, Debug)]
pub struct FunId(pub u32);

#[derive(Clone, Debug)]
pub struct FunDecl {
    pub name: String,
    pub args: Vec<Sort>,
    pub ret: Sort,
    /// Introduced by the solver (not part of the user's model).
    pub internal: bool,
}

#[derive(Clone, PartialEq, Eq, Hash, Debug)]
pub enum Op {
    True,
    False,
    Not,
    And,
    Or,
    Xor,
    Implies,
    Ite,
    Eq,
    Distinct,
    /// Application of a declared function (arity 0 = constant).
    Uf(FunId),
    IntConst(Int),
    RealConst(Rational),
    Add,
    Sub,
    Neg,
    Mul,
    Div,
    IntDiv,
    Mod,
    Abs,
    Le,
    Lt,
    Ge,
    Gt,
    ToReal,
    /// Bit-vector constant: value and width.
    BvConst(Int, u32),
    BvNot,
    BvAnd,
    BvOr,
    BvXor,
    BvNand,
    BvNor,
    BvXnor,
    BvNeg,
    BvAdd,
    BvSub,
    BvMul,
    BvUdiv,
    BvUrem,
    BvSdiv,
    BvSrem,
    BvSmod,
    BvShl,
    BvLshr,
    BvAshr,
    BvUlt,
    BvUle,
    BvUgt,
    BvUge,
    BvSlt,
    BvSle,
    BvSgt,
    BvSge,
    BvComp,
    Concat,
    Extract(u32, u32),
    ZeroExtend(u32),
    SignExtend(u32),
    RotateLeft(u32),
    RotateRight(u32),
    Repeat(u32),
    Select,
    Store,
}

impl Op {
    pub fn name(&self) -> String {
        let s = match self {
            Op::True => "true",
            Op::False => "false",
            Op::Not => "not",
            Op::And => "and",
            Op::Or => "or",
            Op::Xor => "xor",
            Op::Implies => "=>",
            Op::Ite => "ite",
            Op::Eq => "=",
            Op::Distinct => "distinct",
            Op::Add => "+",
            Op::Sub => "-",
            Op::Neg => "-",
            Op::Mul => "*",
            Op::Div => "/",
            Op::IntDiv => "div",
            Op::Mod => "mod",
            Op::Abs => "abs",
            Op::Le => "<=",
            Op::Lt => "<",
            Op::Ge => ">=",
            Op::Gt => ">",
            Op::ToReal => "to_real",
            Op::BvNot => "bvnot",
            Op::BvAnd => "bvand",
            Op::BvOr => "bvor",
            Op::BvXor => "bvxor",
            Op::BvNand => "bvnand",
            Op::BvNor => "bvnor",
            Op::BvXnor => "bvxnor",
            Op::BvNeg => "bvneg",
            Op::BvAdd => "bvadd",
            Op::BvSub => "bvsub",
            Op::BvMul => "bvmul",
            Op::BvUdiv => "bvudiv",
            Op::BvUrem => "bvurem",
            Op::BvSdiv => "bvsdiv",
            Op::BvSrem => "bvsrem",
            Op::BvSmod => "bvsmod",
            Op::BvShl => "bvshl",
            Op::BvLshr => "bvlshr",
            Op::BvAshr => "bvashr",
            Op::BvUlt => "bvult",
            Op::BvUle => "bvule",
            Op::BvUgt => "bvugt",
            Op::BvUge => "bvuge",
            Op::BvSlt => "bvslt",
            Op::BvSle => "bvsle",
            Op::BvSgt => "bvsgt",
            Op::BvSge => "bvsge",
            Op::BvComp => "bvcomp",
            Op::Concat => "concat",
            Op::Select => "select",
            Op::Store => "store",
            Op::Extract(i, j) => return format!("(_ extract {} {})", i, j),
            Op::ZeroExtend(k) => return format!("(_ zero_extend {})", k),
            Op::SignExtend(k) => return format!("(_ sign_extend {})", k),
            Op::RotateLeft(k) => return format!("(_ rotate_left {})", k),
            Op::RotateRight(k) => return format!("(_ rotate_right {})", k),
            Op::Repeat(k) => return format!("(_ repeat {})", k),
            Op::Uf(_) | Op::IntConst(_) | Op::RealConst(_) | Op::BvConst(..) => "<leaf>",
        };
        s.to_string()
    }
}

#[derive(Clone, Debug)]
pub struct TermData {
    pub op: Op,
    pub args: Vec<TermId>,
    pub sort: Sort,
}

pub struct TermManager {
    terms: Vec<TermData>,
    table: HashMap<(Op, Vec<TermId>), TermId>,
    funs: Vec<FunDecl>,
    fresh: u32,
}

impl Default for TermManager {
    fn default() -> Self {
        TermManager::new()
    }
}

fn all_same(sorts: &[&Sort]) -> bool {
    sorts.windows(2).all(|w| w[0] == w[1])
}

impl TermManager {
    pub fn new() -> TermManager {
        let mut tm = TermManager {
            terms: Vec::new(),
            table: HashMap::new(),
            funs: Vec::new(),
            fresh: 0,
        };
        tm.intern(Op::True, vec![], Sort::Bool);
        tm.intern(Op::False, vec![], Sort::Bool);
        tm
    }

    pub fn num_terms(&self) -> usize {
        self.terms.len()
    }

    pub fn tru(&self) -> TermId {
        TermId(0)
    }

    pub fn fls(&self) -> TermId {
        TermId(1)
    }

    pub fn data(&self, t: TermId) -> &TermData {
        &self.terms[t.index()]
    }

    pub fn op(&self, t: TermId) -> &Op {
        &self.terms[t.index()].op
    }

    pub fn args(&self, t: TermId) -> &[TermId] {
        &self.terms[t.index()].args
    }

    pub fn sort(&self, t: TermId) -> &Sort {
        &self.terms[t.index()].sort
    }

    pub fn fun(&self, f: FunId) -> &FunDecl {
        &self.funs[f.0 as usize]
    }

    pub fn funs(&self) -> impl Iterator<Item = (FunId, &FunDecl)> {
        self.funs
            .iter()
            .enumerate()
            .map(|(i, d)| (FunId(i as u32), d))
    }

    fn intern(&mut self, op: Op, args: Vec<TermId>, sort: Sort) -> TermId {
        let key = (op, args);
        if let Some(&t) = self.table.get(&key) {
            return t;
        }
        let id = TermId(self.terms.len() as u32);
        self.terms.push(TermData {
            op: key.0.clone(),
            args: key.1.clone(),
            sort,
        });
        self.table.insert(key, id);
        id
    }

    /// Finds an existing term without creating it.
    pub fn lookup(&self, op: &Op, args: &[TermId]) -> Option<TermId> {
        self.table.get(&(op.clone(), args.to_vec())).copied()
    }

    pub fn declare_fun(&mut self, name: &str, args: Vec<Sort>, ret: Sort) -> FunId {
        self.funs.push(FunDecl {
            name: name.to_string(),
            args,
            ret,
            internal: false,
        });
        FunId((self.funs.len() - 1) as u32)
    }

    /// A fresh internal constant of the given sort.
    pub fn fresh_const(&mut self, prefix: &str, sort: Sort) -> TermId {
        self.fresh += 1;
        let name = format!("{}!{}", prefix, self.fresh);
        self.funs.push(FunDecl {
            name,
            args: vec![],
            ret: sort.clone(),
            internal: true,
        });
        let f = FunId((self.funs.len() - 1) as u32);
        self.intern(Op::Uf(f), vec![], sort)
    }

    pub fn mk_const(&mut self, f: FunId) -> TermId {
        self.mk(Op::Uf(f), vec![]).expect("constant")
    }

    pub fn mk_bool(&self, b: bool) -> TermId {
        if b {
            self.tru()
        } else {
            self.fls()
        }
    }

    pub fn mk_int(&mut self, v: Int) -> TermId {
        self.intern(Op::IntConst(v), vec![], Sort::Int)
    }

    pub fn mk_real(&mut self, v: Rational) -> TermId {
        self.intern(Op::RealConst(v), vec![], Sort::Real)
    }

    /// An arithmetic constant of the given sort (Int requires an integer).
    pub fn mk_num(&mut self, v: Rational, sort: &Sort) -> TermId {
        if *sort == Sort::Int {
            assert!(v.is_integer());
            self.mk_int(v.numer().clone())
        } else {
            self.mk_real(v)
        }
    }

    pub fn mk_bv(&mut self, v: Int, width: u32) -> TermId {
        let m = Int::pow2(width as usize);
        let (_, r) = v.divrem_euclid(&m);
        self.intern(Op::BvConst(r, width), vec![], Sort::BitVec(width))
    }

    pub fn mk_not(&mut self, a: TermId) -> TermId {
        self.mk(Op::Not, vec![a]).unwrap()
    }

    pub fn mk_and(&mut self, args: Vec<TermId>) -> TermId {
        match args.len() {
            0 => self.tru(),
            1 => args[0],
            _ => self.mk(Op::And, args).unwrap(),
        }
    }

    pub fn mk_or(&mut self, args: Vec<TermId>) -> TermId {
        match args.len() {
            0 => self.fls(),
            1 => args[0],
            _ => self.mk(Op::Or, args).unwrap(),
        }
    }

    pub fn mk_eq(&mut self, a: TermId, b: TermId) -> TermId {
        self.mk(Op::Eq, vec![a, b]).unwrap()
    }

    pub fn mk_ite(&mut self, c: TermId, a: TermId, b: TermId) -> TermId {
        self.mk(Op::Ite, vec![c, a, b]).unwrap()
    }

    /// Builds a term after checking argument sorts.
    pub fn mk(&mut self, op: Op, args: Vec<TermId>) -> Result<TermId, String> {
        let sort = self.check(&op, &args)?;
        Ok(self.intern(op, args, sort))
    }

    fn check(&self, op: &Op, args: &[TermId]) -> Result<Sort, String> {
        let sorts: Vec<&Sort> = args.iter().map(|&a| self.sort(a)).collect();
        let n = args.len();
        let err = |msg: &str| -> Result<Sort, String> {
            let ss: Vec<String> = sorts.iter().map(|s| s.to_string()).collect();
            Err(format!(
                "ill-sorted application of '{}' to ({}): {}",
                op.name(),
                ss.join(" "),
                msg
            ))
        };
        let all_bool = sorts.iter().all(|s| **s == Sort::Bool);
        let bv_w = |i: usize| sorts[i].bv_width();
        match op {
            Op::True | Op::False => Ok(Sort::Bool),
            Op::Not => {
                if n == 1 && all_bool {
                    Ok(Sort::Bool)
                } else {
                    err("expected one Bool")
                }
            }
            Op::And | Op::Or | Op::Xor | Op::Implies => {
                if n >= 1 && all_bool {
                    Ok(Sort::Bool)
                } else {
                    err("expected Bool arguments")
                }
            }
            Op::Ite => {
                if n == 3 && *sorts[0] == Sort::Bool && sorts[1] == sorts[2] {
                    Ok(sorts[1].clone())
                } else {
                    err("expected (ite Bool T T)")
                }
            }
            Op::Eq | Op::Distinct => {
                if n >= 2 && all_same(&sorts) {
                    Ok(Sort::Bool)
                } else {
                    err("arguments must have the same sort")
                }
            }
            Op::Uf(f) => {
                let d = self.fun(*f);
                if d.args.len() != n || d.args.iter().zip(sorts.iter()).any(|(a, b)| a != *b) {
                    return err(&format!("'{}' has a different signature", d.name));
                }
                Ok(d.ret.clone())
            }
            Op::IntConst(_) => Ok(Sort::Int),
            Op::RealConst(_) => Ok(Sort::Real),
            Op::Add | Op::Sub | Op::Mul => {
                if n >= 1 && sorts[0].is_arith() && all_same(&sorts) {
                    Ok(sorts[0].clone())
                } else {
                    err("expected arithmetic arguments of one sort")
                }
            }
            Op::Neg => {
                if n == 1 && sorts[0].is_arith() {
                    Ok(sorts[0].clone())
                } else {
                    err("expected one arithmetic argument")
                }
            }
            Op::Div => {
                if n >= 2 && sorts.iter().all(|s| **s == Sort::Real) {
                    Ok(Sort::Real)
                } else {
                    err("expected Real arguments")
                }
            }
            Op::IntDiv | Op::Mod => {
                if n == 2 && sorts.iter().all(|s| **s == Sort::Int) {
                    Ok(Sort::Int)
                } else {
                    err("expected two Int arguments")
                }
            }
            Op::Abs => {
                if n == 1 && *sorts[0] == Sort::Int {
                    Ok(Sort::Int)
                } else {
                    err("expected one Int argument")
                }
            }
            Op::Le | Op::Lt | Op::Ge | Op::Gt => {
                if n == 2 && sorts[0].is_arith() && all_same(&sorts) {
                    Ok(Sort::Bool)
                } else {
                    err("expected two arithmetic arguments of one sort")
                }
            }
            Op::ToReal => {
                if n == 1 && *sorts[0] == Sort::Int {
                    Ok(Sort::Real)
                } else {
                    err("expected one Int argument")
                }
            }
            Op::BvConst(..) => unreachable!("built with mk_bv"),
            Op::BvNot | Op::BvNeg => match (n, bv_w(0)) {
                (1, Some(w)) => Ok(Sort::BitVec(w)),
                _ => err("expected one bit-vector"),
            },
            Op::BvAnd
            | Op::BvOr
            | Op::BvXor
            | Op::BvNand
            | Op::BvNor
            | Op::BvXnor
            | Op::BvAdd
            | Op::BvSub
            | Op::BvMul
            | Op::BvUdiv
            | Op::BvUrem
            | Op::BvSdiv
            | Op::BvSrem
            | Op::BvSmod
            | Op::BvShl
            | Op::BvLshr
            | Op::BvAshr => match bv_w(0) {
                Some(w) if n == 2 && all_same(&sorts) => Ok(Sort::BitVec(w)),
                _ => err("expected two bit-vectors of equal width"),
            },
            Op::BvComp => match bv_w(0) {
                Some(_) if n == 2 && all_same(&sorts) => Ok(Sort::BitVec(1)),
                _ => err("expected two bit-vectors of equal width"),
            },
            Op::BvUlt
            | Op::BvUle
            | Op::BvUgt
            | Op::BvUge
            | Op::BvSlt
            | Op::BvSle
            | Op::BvSgt
            | Op::BvSge => match bv_w(0) {
                Some(_) if n == 2 && all_same(&sorts) => Ok(Sort::Bool),
                _ => err("expected two bit-vectors of equal width"),
            },
            Op::Concat => {
                if n == 2 {
                    if let (Some(a), Some(b)) = (bv_w(0), bv_w(1)) {
                        return Ok(Sort::BitVec(a + b));
                    }
                }
                err("expected two bit-vectors")
            }
            Op::Extract(i, j) => match bv_w(0) {
                Some(w) if n == 1 && i >= j && *i < w => Ok(Sort::BitVec(i - j + 1)),
                _ => err("bad extract indices"),
            },
            Op::ZeroExtend(k) | Op::SignExtend(k) => match bv_w(0) {
                Some(w) if n == 1 => Ok(Sort::BitVec(w + k)),
                _ => err("expected one bit-vector"),
            },
            Op::RotateLeft(_) | Op::RotateRight(_) => match bv_w(0) {
                Some(w) if n == 1 => Ok(Sort::BitVec(w)),
                _ => err("expected one bit-vector"),
            },
            Op::Repeat(k) => match bv_w(0) {
                Some(w) if n == 1 && *k >= 1 => Ok(Sort::BitVec(w * k)),
                _ => err("expected one bit-vector and a positive count"),
            },
            Op::Select => match sorts.first() {
                Some(Sort::Array(p)) if n == 2 && p.0 == *sorts[1] => Ok(p.1.clone()),
                _ => err("expected (select (Array I E) I)"),
            },
            Op::Store => match sorts.first() {
                Some(Sort::Array(p)) if n == 3 && p.0 == *sorts[1] && p.1 == *sorts[2] => {
                    Ok(sorts[0].clone())
                }
                _ => err("expected (store (Array I E) I E)"),
            },
        }
    }

    /// Renders a term in SMT-LIB syntax (shared subterms are repeated).
    pub fn display(&self, t: TermId) -> String {
        let mut s = String::new();
        self.write_term(t, &mut s);
        s
    }

    fn write_term(&self, t: TermId, out: &mut String) {
        let d = self.data(t);
        match &d.op {
            Op::Uf(f) if d.args.is_empty() => out.push_str(&quote_symbol(&self.fun(*f).name)),
            Op::IntConst(v) => out.push_str(&fmt_int(v)),
            Op::RealConst(v) => out.push_str(&fmt_real(v)),
            Op::BvConst(v, w) => out.push_str(&fmt_bv(v, *w)),
            Op::True | Op::False => out.push_str(&d.op.name()),
            op => {
                out.push('(');
                match op {
                    Op::Uf(f) => out.push_str(&quote_symbol(&self.fun(*f).name)),
                    _ => out.push_str(&op.name()),
                }
                for &a in &d.args {
                    out.push(' ');
                    self.write_term(a, out);
                }
                out.push(')');
            }
        }
    }
}

pub fn quote_symbol(name: &str) -> String {
    let simple = !name.is_empty()
        && !name.as_bytes()[0].is_ascii_digit()
        && name
            .chars()
            .all(|c| c.is_ascii_alphanumeric() || "~!@$%^&*_-+=<>.?/".contains(c));
    if simple {
        name.to_string()
    } else {
        format!("|{}|", name)
    }
}

pub fn fmt_int(v: &Int) -> String {
    if v.is_negative() {
        format!("(- {})", v.abs())
    } else {
        v.to_string()
    }
}

pub fn fmt_real(v: &Rational) -> String {
    let body = if v.is_integer() {
        format!("{}.0", v.numer().abs())
    } else {
        format!("(/ {}.0 {}.0)", v.numer().abs(), v.denom())
    };
    if v.is_negative() {
        format!("(- {})", body)
    } else {
        body
    }
}

pub fn fmt_bv(v: &Int, width: u32) -> String {
    let bits = v.to_bits(width as usize);
    if width % 4 == 0 {
        let mut s = String::from("#x");
        for chunk in (0..width as usize / 4).rev() {
            let mut d = 0;
            for b in 0..4 {
                if bits[chunk * 4 + b] {
                    d |= 1 << b;
                }
            }
            s.push(std::char::from_digit(d, 16).unwrap());
        }
        s
    } else {
        let mut s = String::from("#b");
        for b in bits.iter().rev() {
            s.push(if *b { '1' } else { '0' });
        }
        s
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn hash_consing() {
        let mut tm = TermManager::new();
        let f = tm.declare_fun("x", vec![], Sort::Int);
        let x = tm.mk_const(f);
        let one = tm.mk_int(Int::one());
        let a = tm.mk(Op::Add, vec![x, one]).unwrap();
        let b = tm.mk(Op::Add, vec![x, one]).unwrap();
        assert_eq!(a, b);
        assert_eq!(tm.display(a), "(+ x 1)");
        assert_eq!(*tm.sort(a), Sort::Int);
    }

    #[test]
    fn type_errors() {
        let mut tm = TermManager::new();
        let f = tm.declare_fun("x", vec![], Sort::Int);
        let x = tm.mk_const(f);
        let t = tm.tru();
        assert!(tm.mk(Op::Add, vec![x, t]).is_err());
        assert!(tm.mk(Op::Not, vec![x]).is_err());
        let bv = tm.mk_bv(Int::from(5), 4);
        assert!(tm.mk(Op::Extract(4, 0), vec![bv]).is_err());
        let ex = tm.mk(Op::Extract(3, 1), vec![bv]).unwrap();
        assert_eq!(*tm.sort(ex), Sort::BitVec(3));
    }

    #[test]
    fn formatting() {
        assert_eq!(fmt_bv(&Int::from(10), 4), "#xa");
        assert_eq!(fmt_bv(&Int::from(5), 3), "#b101");
        assert_eq!(fmt_int(&Int::from(-3)), "(- 3)");
        assert_eq!(
            fmt_real(&Rational::new(Int::from(-1), Int::from(2))),
            "(- (/ 1.0 2.0))"
        );
        assert_eq!(quote_symbol("a b"), "|a b|");
        let mut tm = TermManager::new();
        let b = tm.mk_bv(Int::from(-1), 8);
        assert_eq!(tm.display(b), "#xff");
    }
}
