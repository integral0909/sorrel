//! Random SMT-LIB script generation for differential testing.
//!
//! Each generator writes a small script for one logic: declarations, a
//! handful of random clauses over random atoms, and one or more
//! `check-sat` commands (sometimes inside `push`/`pop`, sometimes with
//! `check-sat-assuming`).

use std::fmt::Write as _;

/// A small xorshift generator (deterministic across platforms).
pub struct Rng(u64);

impl Rng {
    pub fn new(seed: u64) -> Rng {
        Rng(seed.wrapping_mul(0x9E37_79B9_7F4A_7C15) | 1)
    }

    pub fn next_u64(&mut self) -> u64 {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        self.0
    }

    pub fn below(&mut self, n: usize) -> usize {
        (self.next_u64() % n as u64) as usize
    }

    pub fn chance(&mut self, percent: usize) -> bool {
        self.below(100) < percent
    }

    pub fn pick<'a, T>(&mut self, xs: &'a [T]) -> &'a T {
        &xs[self.below(xs.len())]
    }

    pub fn range(&mut self, lo: i64, hi: i64) -> i64 {
        lo + (self.next_u64() % ((hi - lo + 1) as u64)) as i64
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Logic {
    QfUf,
    QfLra,
    QfLia,
    QfBv,
    QfUflra,
    QfUflia,
    QfAlia,
}

impl Logic {
    pub const ALL: [Logic; 7] = [
        Logic::QfUf,
        Logic::QfLra,
        Logic::QfLia,
        Logic::QfBv,
        Logic::QfUflra,
        Logic::QfUflia,
        Logic::QfAlia,
    ];

    pub fn name(self) -> &'static str {
        match self {
            Logic::QfUf => "QF_UF",
            Logic::QfLra => "QF_LRA",
            Logic::QfLia => "QF_LIA",
            Logic::QfBv => "QF_BV",
            Logic::QfUflra => "QF_UFLRA",
            Logic::QfUflia => "QF_UFLIA",
            Logic::QfAlia => "QF_ALIA",
        }
    }
}

struct Gen<'a> {
    rng: &'a mut Rng,
    logic: Logic,
    bools: usize,
    vars: usize,
    width: u32,
}

fn int_lit(v: i64) -> String {
    if v < 0 {
        format!("(- {})", -v)
    } else {
        v.to_string()
    }
}

impl Gen<'_> {
    fn arith_sort(&self) -> &'static str {
        match self.logic {
            Logic::QfLra | Logic::QfUflra => "Real",
            _ => "Int",
        }
    }

    fn is_real(&self) -> bool {
        self.arith_sort() == "Real"
    }

    fn has_uf(&self) -> bool {
        matches!(self.logic, Logic::QfUf | Logic::QfUflra | Logic::QfUflia)
    }

    fn constant(&mut self) -> String {
        let v = self.rng.range(-6, 6);
        if self.is_real() {
            match self.rng.below(4) {
                0 => format!("(/ {} {})", int_lit(v), self.rng.range(1, 4)),
                1 => {
                    let s = if v < 0 { "-" } else { "" };
                    let d = format!("{}.{}", v.abs(), self.rng.below(10));
                    if s.is_empty() {
                        d
                    } else {
                        format!("(- {})", d)
                    }
                }
                _ => {
                    if v < 0 {
                        format!("(- {}.0)", -v)
                    } else {
                        format!("{}.0", v)
                    }
                }
            }
        } else {
            int_lit(v)
        }
    }

    fn uf_term(&mut self, depth: usize) -> String {
        // Terms of the uninterpreted sort U.
        if depth == 0 || self.rng.chance(35) {
            return format!("a{}", self.rng.below(self.vars));
        }
        match self.rng.below(4) {
            0 | 1 => format!("(f {})", self.uf_term(depth - 1)),
            2 => format!(
                "(g {} {})",
                self.uf_term(depth - 1),
                self.uf_term(depth - 1)
            ),
            _ => format!(
                "(ite {} {} {})",
                self.bool_atom(depth - 1),
                self.uf_term(depth - 1),
                self.uf_term(depth - 1)
            ),
        }
    }

    fn array_term(&mut self, depth: usize) -> String {
        if depth == 0 || self.rng.chance(40) {
            return format!("m{}", self.rng.below(2));
        }
        if self.rng.chance(80) {
            format!(
                "(store {} {} {})",
                self.array_term(depth - 1),
                self.arith_term(0),
                self.arith_term(0)
            )
        } else {
            format!(
                "(ite {} {} {})",
                self.bool_atom(depth - 1),
                self.array_term(depth - 1),
                self.array_term(depth - 1)
            )
        }
    }

    fn arith_term(&mut self, depth: usize) -> String {
        if self.logic == Logic::QfAlia && depth > 0 && self.rng.chance(30) {
            return format!(
                "(select {} {})",
                self.array_term(depth - 1),
                self.arith_term(0)
            );
        }
        if depth == 0 || self.rng.chance(30) {
            return if self.rng.chance(80) {
                format!("x{}", self.rng.below(self.vars))
            } else {
                self.constant()
            };
        }
        let uf = matches!(self.logic, Logic::QfUflra | Logic::QfUflia);
        let choices = if uf { 8 } else { 6 };
        match self.rng.below(choices) {
            0 | 1 => {
                let n = 2 + self.rng.below(2);
                let parts: Vec<String> = (0..n).map(|_| self.arith_term(depth - 1)).collect();
                format!("(+ {})", parts.join(" "))
            }
            2 => format!(
                "(- {} {})",
                self.arith_term(depth - 1),
                self.arith_term(depth - 1)
            ),
            3 => format!("(* {} {})", self.constant(), self.arith_term(depth - 1)),
            4 => {
                if !self.is_real() && self.rng.chance(50) {
                    let op = *self.rng.pick(&["div", "mod"]);
                    let k = *self.rng.pick(&[2, 3, -3, 5]);
                    format!("({} {} {})", op, self.arith_term(depth - 1), int_lit(k))
                } else if !self.is_real() && self.rng.chance(30) {
                    format!("(abs {})", self.arith_term(depth - 1))
                } else {
                    format!("(- {})", self.arith_term(depth - 1))
                }
            }
            5 => format!(
                "(ite {} {} {})",
                self.bool_atom(depth - 1),
                self.arith_term(depth - 1),
                self.arith_term(depth - 1)
            ),
            6 => format!("(h {})", self.arith_term(depth - 1)),
            _ => format!(
                "(k {} {})",
                self.arith_term(depth - 1),
                self.arith_term(depth - 1)
            ),
        }
    }

    fn bv_term(&mut self, depth: usize) -> String {
        let w = self.width;
        if depth == 0 || self.rng.chance(25) {
            return if self.rng.chance(75) {
                format!("v{}", self.rng.below(self.vars))
            } else {
                let v = self.rng.next_u64() & ((1u64 << w) - 1);
                format!("(_ bv{} {})", v, w)
            };
        }
        let bin = [
            "bvadd", "bvsub", "bvmul", "bvudiv", "bvurem", "bvsdiv", "bvsrem", "bvsmod", "bvshl",
            "bvlshr", "bvashr", "bvand", "bvor", "bvxor", "bvnand", "bvnor", "bvxnor",
        ];
        match self.rng.below(10) {
            0..=4 => {
                let op = *self.rng.pick(&bin);
                format!(
                    "({} {} {})",
                    op,
                    self.bv_term(depth - 1),
                    self.bv_term(depth - 1)
                )
            }
            5 => format!(
                "({} {})",
                self.rng.pick(&["bvnot", "bvneg"]),
                self.bv_term(depth - 1)
            ),
            6 => {
                // extract + extend back to width w
                let hi = self.rng.below(w as usize) as u32;
                let lo = self.rng.below(hi as usize + 1) as u32;
                let ext = w - (hi - lo + 1);
                let kind = *self.rng.pick(&["zero_extend", "sign_extend"]);
                format!(
                    "((_ {} {}) ((_ extract {} {}) {}))",
                    kind,
                    ext,
                    hi,
                    lo,
                    self.bv_term(depth - 1)
                )
            }
            7 => {
                let k = self.rng.below(w as usize + 2);
                let kind = *self.rng.pick(&["rotate_left", "rotate_right"]);
                format!("((_ {} {}) {})", kind, k, self.bv_term(depth - 1))
            }
            8 => {
                // concat of two halves
                let half = w / 2;
                format!(
                    "(concat ((_ extract {} 0) {}) ((_ extract {} {}) {}))",
                    w - half - 1,
                    self.bv_term(depth - 1),
                    w - 1,
                    w - half,
                    self.bv_term(depth - 1)
                )
            }
            _ => format!(
                "(ite {} {} {})",
                self.bool_atom(depth - 1),
                self.bv_term(depth - 1),
                self.bv_term(depth - 1)
            ),
        }
    }

    fn bool_atom(&mut self, depth: usize) -> String {
        if self.bools > 0 && self.rng.chance(15) {
            return format!("p{}", self.rng.below(self.bools));
        }
        match self.logic {
            Logic::QfUf => {
                if self.rng.chance(25) {
                    format!("(q {})", self.uf_term(depth))
                } else if self.rng.chance(10) {
                    format!(
                        "(distinct {} {} {})",
                        self.uf_term(depth),
                        self.uf_term(depth),
                        self.uf_term(depth)
                    )
                } else {
                    format!("(= {} {})", self.uf_term(depth), self.uf_term(depth))
                }
            }
            Logic::QfBv => {
                let ops = [
                    "=", "bvult", "bvule", "bvugt", "bvuge", "bvslt", "bvsle", "bvsgt", "bvsge",
                ];
                let op = *self.rng.pick(&ops);
                format!("({} {} {})", op, self.bv_term(depth), self.bv_term(depth))
            }
            Logic::QfAlia if self.rng.chance(20) => {
                format!("(= {} {})", self.array_term(depth), self.array_term(depth))
            }
            _ => {
                let ops = ["<=", "<", ">=", ">", "=", "=", "distinct"];
                let op = *self.rng.pick(&ops);
                format!(
                    "({} {} {})",
                    op,
                    self.arith_term(depth),
                    self.arith_term(depth)
                )
            }
        }
    }

    fn literal(&mut self) -> String {
        let a = self.bool_atom(2);
        if self.rng.chance(40) {
            format!("(not {})", a)
        } else {
            a
        }
    }

    fn clause(&mut self) -> String {
        let n = 1 + self.rng.below(3);
        let lits: Vec<String> = (0..n).map(|_| self.literal()).collect();
        if n == 1 {
            lits[0].clone()
        } else if self.rng.chance(15) {
            format!("(=> {} {})", lits[0], lits[1..].join(" "))
        } else {
            format!("(or {})", lits.join(" "))
        }
    }
}

/// Generates one random script for `logic`.
pub fn generate(logic: Logic, rng: &mut Rng) -> String {
    let mut g = Gen {
        bools: rng.below(3),
        vars: 2 + rng.below(3),
        width: *rng.pick(&[3u32, 4, 6, 8]),
        logic,
        rng,
    };
    let mut s = String::new();
    let _ = writeln!(s, "(set-logic {})", logic.name());
    for i in 0..g.bools {
        let _ = writeln!(s, "(declare-const p{} Bool)", i);
    }
    match logic {
        Logic::QfUf => {
            s.push_str("(declare-sort U 0)\n(declare-fun f (U) U)\n(declare-fun g (U U) U)\n(declare-fun q (U) Bool)\n");
            for i in 0..g.vars {
                let _ = writeln!(s, "(declare-const a{} U)", i);
            }
        }
        Logic::QfBv => {
            for i in 0..g.vars {
                let _ = writeln!(s, "(declare-const v{} (_ BitVec {}))", i, g.width);
            }
        }
        _ => {
            let srt = g.arith_sort();
            for i in 0..g.vars {
                let _ = writeln!(s, "(declare-const x{} {})", i, srt);
            }
            if logic == Logic::QfAlia {
                s.push_str(
                    "(declare-const m0 (Array Int Int))\n(declare-const m1 (Array Int Int))\n",
                );
            }
            if g.has_uf() {
                let _ = writeln!(s, "(declare-fun h ({}) {})", srt, srt);
                let _ = writeln!(s, "(declare-fun k ({} {}) {})", srt, srt, srt);
            }
        }
    }
    let n = if logic == Logic::QfAlia {
        3 + g.rng.below(6)
    } else {
        4 + g.rng.below(12)
    };
    for _ in 0..n {
        let c = g.clause();
        let _ = writeln!(s, "(assert {})", c);
    }
    s.push_str("(check-sat)\n");
    if g.rng.chance(50) {
        s.push_str("(push 1)\n");
        for _ in 0..1 + g.rng.below(3) {
            let c = g.clause();
            let _ = writeln!(s, "(assert {})", c);
        }
        s.push_str("(check-sat)\n(pop 1)\n");
    }
    if g.bools > 0 && g.rng.chance(50) {
        let neg = if g.rng.chance(50) { "(not p0)" } else { "p0" };
        let _ = writeln!(s, "(check-sat-assuming ({}))", neg);
    }
    s
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn scripts_parse() {
        let mut rng = Rng::new(1);
        for logic in Logic::ALL {
            for _ in 0..20 {
                let s = generate(logic, &mut rng);
                assert!(crate::sexp::parse_all(&s).is_ok(), "{}", s);
            }
        }
    }
}
