//! Gate construction with Tseitin clauses, and bit-vector circuits.
//!
//! Bit-vectors are vectors of literals, least significant bit first.
//! Gates fold constants and share structurally equal AND/XOR gates.

use sorrel_sat::{Lit, Solver};
use std::collections::HashMap;

pub struct Gates {
    t: Lit,
    and_cache: HashMap<(Lit, Lit), Lit>,
    xor_cache: HashMap<(Lit, Lit), Lit>,
    pub gates: usize,
}

impl Gates {
    pub fn new(sat: &mut Solver) -> Gates {
        let v = sat.new_var();
        sat.add_clause(&[v.positive()]);
        Gates {
            t: v.positive(),
            and_cache: HashMap::new(),
            xor_cache: HashMap::new(),
            gates: 0,
        }
    }

    pub fn tru(&self) -> Lit {
        self.t
    }

    pub fn fls(&self) -> Lit {
        !self.t
    }

    pub fn constant(&self, b: bool) -> Lit {
        if b {
            self.t
        } else {
            !self.t
        }
    }

    pub fn is_const(&self, l: Lit) -> Option<bool> {
        if l == self.t {
            Some(true)
        } else if l == !self.t {
            Some(false)
        } else {
            None
        }
    }

    pub fn and(&mut self, sat: &mut Solver, a: Lit, b: Lit) -> Lit {
        let f = self.fls();
        if a == f || b == f || a == !b {
            return f;
        }
        if a == self.t || a == b {
            return b;
        }
        if b == self.t {
            return a;
        }
        let key = if a < b { (a, b) } else { (b, a) };
        if let Some(&g) = self.and_cache.get(&key) {
            return g;
        }
        let v = sat.new_var().positive();
        sat.add_clause(&[!v, a]);
        sat.add_clause(&[!v, b]);
        sat.add_clause(&[v, !a, !b]);
        self.gates += 1;
        self.and_cache.insert(key, v);
        v
    }

    pub fn or(&mut self, sat: &mut Solver, a: Lit, b: Lit) -> Lit {
        !self.and(sat, !a, !b)
    }

    pub fn xor(&mut self, sat: &mut Solver, a: Lit, b: Lit) -> Lit {
        match (self.is_const(a), self.is_const(b)) {
            (Some(x), _) => return if x { !b } else { b },
            (_, Some(y)) => return if y { !a } else { a },
            _ => {}
        }
        if a == b {
            return self.fls();
        }
        if a == !b {
            return self.t;
        }
        // Normalize polarity: xor(!a, b) = !xor(a, b).
        let neg = !a.is_positive() ^ !b.is_positive();
        let (pa, pb) = (a.var().positive(), b.var().positive());
        let key = if pa < pb { (pa, pb) } else { (pb, pa) };
        let g = match self.xor_cache.get(&key) {
            Some(&g) => g,
            None => {
                let v = sat.new_var().positive();
                let (x, y) = key;
                sat.add_clause(&[!v, x, y]);
                sat.add_clause(&[!v, !x, !y]);
                sat.add_clause(&[v, !x, y]);
                sat.add_clause(&[v, x, !y]);
                self.gates += 1;
                self.xor_cache.insert(key, v);
                v
            }
        };
        if neg {
            !g
        } else {
            g
        }
    }

    pub fn iff(&mut self, sat: &mut Solver, a: Lit, b: Lit) -> Lit {
        !self.xor(sat, a, b)
    }

    /// `c ? a : b`
    pub fn mux(&mut self, sat: &mut Solver, c: Lit, a: Lit, b: Lit) -> Lit {
        match self.is_const(c) {
            Some(true) => return a,
            Some(false) => return b,
            None => {}
        }
        if a == b {
            return a;
        }
        if self.is_const(a).is_some() || self.is_const(b).is_some() || a == !b {
            let x = self.and(sat, c, a);
            let y = self.and(sat, !c, b);
            return self.or(sat, x, y);
        }
        let v = sat.new_var().positive();
        sat.add_clause(&[!c, !a, v]);
        sat.add_clause(&[!c, a, !v]);
        sat.add_clause(&[c, !b, v]);
        sat.add_clause(&[c, b, !v]);
        // Redundant clauses that help propagation.
        sat.add_clause(&[!a, !b, v]);
        sat.add_clause(&[a, b, !v]);
        self.gates += 1;
        v
    }

    pub fn and_n(&mut self, sat: &mut Solver, lits: &[Lit]) -> Lit {
        let mut xs: Vec<Lit> = Vec::with_capacity(lits.len());
        for &l in lits {
            match self.is_const(l) {
                Some(false) => return self.fls(),
                Some(true) => {}
                None => xs.push(l),
            }
        }
        xs.sort();
        xs.dedup();
        if xs.windows(2).any(|w| w[0] == !w[1]) {
            return self.fls();
        }
        match xs.len() {
            0 => self.t,
            1 => xs[0],
            2 => self.and(sat, xs[0], xs[1]),
            _ => {
                let v = sat.new_var().positive();
                let mut big = vec![v];
                for &x in &xs {
                    sat.add_clause(&[!v, x]);
                    big.push(!x);
                }
                sat.add_clause(&big);
                self.gates += 1;
                v
            }
        }
    }

    pub fn or_n(&mut self, sat: &mut Solver, lits: &[Lit]) -> Lit {
        let neg: Vec<Lit> = lits.iter().map(|&l| !l).collect();
        !self.and_n(sat, &neg)
    }

    // ---- bit-vector circuits ----

    pub fn const_bits(&self, bits: &[bool]) -> Vec<Lit> {
        bits.iter().map(|&b| self.constant(b)).collect()
    }

    pub fn add(&mut self, sat: &mut Solver, a: &[Lit], b: &[Lit], cin: Lit) -> (Vec<Lit>, Lit) {
        let mut c = cin;
        let mut out = Vec::with_capacity(a.len());
        for i in 0..a.len() {
            let ab = self.xor(sat, a[i], b[i]);
            out.push(self.xor(sat, ab, c));
            let g = self.and(sat, a[i], b[i]);
            let p = self.and(sat, ab, c);
            c = self.or(sat, g, p);
        }
        (out, c)
    }

    pub fn not_bits(&self, a: &[Lit]) -> Vec<Lit> {
        a.iter().map(|&l| !l).collect()
    }

    pub fn neg(&mut self, sat: &mut Solver, a: &[Lit]) -> Vec<Lit> {
        let zero = vec![self.fls(); a.len()];
        let na = self.not_bits(a);
        self.add(sat, &na, &zero, self.t).0
    }

    pub fn sub(&mut self, sat: &mut Solver, a: &[Lit], b: &[Lit]) -> Vec<Lit> {
        let nb = self.not_bits(b);
        self.add(sat, a, &nb, self.t).0
    }

    pub fn mul(&mut self, sat: &mut Solver, a: &[Lit], b: &[Lit]) -> Vec<Lit> {
        let n = a.len();
        let mut acc = vec![self.fls(); n];
        for i in 0..n {
            if self.is_const(b[i]) == Some(false) {
                continue;
            }
            let mut partial = vec![self.fls(); n];
            for j in 0..n - i {
                partial[i + j] = self.and(sat, a[j], b[i]);
            }
            acc = self.add(sat, &acc, &partial, self.fls()).0;
        }
        acc
    }

    /// Unsigned division and remainder with SMT-LIB semantics for a zero
    /// divisor (quotient all ones, remainder = dividend).
    pub fn udivrem(&mut self, sat: &mut Solver, a: &[Lit], b: &[Lit]) -> (Vec<Lit>, Vec<Lit>) {
        let n = a.len();
        let mut q = vec![self.fls(); n];
        let mut r = vec![self.fls(); n];
        let mut bext = b.to_vec();
        bext.push(self.fls());
        let nb = self.not_bits(&bext);
        for i in (0..n).rev() {
            let mut shifted = vec![a[i]];
            shifted.extend_from_slice(&r);
            let (diff, carry) = self.add(sat, &shifted, &nb, self.t);
            q[i] = carry;
            for k in 0..n {
                r[k] = self.mux(sat, carry, diff[k], shifted[k]);
            }
        }
        (q, r)
    }

    /// Unsigned a < b.
    pub fn ult(&mut self, sat: &mut Solver, a: &[Lit], b: &[Lit]) -> Lit {
        let nb = self.not_bits(b);
        let (_, carry) = self.add(sat, a, &nb, self.t);
        !carry
    }

    pub fn ule(&mut self, sat: &mut Solver, a: &[Lit], b: &[Lit]) -> Lit {
        !self.ult(sat, b, a)
    }

    fn flip_msb(&self, a: &[Lit]) -> Vec<Lit> {
        let mut v = a.to_vec();
        let n = v.len();
        v[n - 1] = !v[n - 1];
        v
    }

    pub fn slt(&mut self, sat: &mut Solver, a: &[Lit], b: &[Lit]) -> Lit {
        let (fa, fb) = (self.flip_msb(a), self.flip_msb(b));
        self.ult(sat, &fa, &fb)
    }

    pub fn sle(&mut self, sat: &mut Solver, a: &[Lit], b: &[Lit]) -> Lit {
        !self.slt(sat, b, a)
    }

    pub fn eq(&mut self, sat: &mut Solver, a: &[Lit], b: &[Lit]) -> Lit {
        let mut xs = Vec::with_capacity(a.len());
        for i in 0..a.len() {
            xs.push(self.iff(sat, a[i], b[i]));
        }
        self.and_n(sat, &xs)
    }

    pub fn mux_bits(&mut self, sat: &mut Solver, c: Lit, a: &[Lit], b: &[Lit]) -> Vec<Lit> {
        (0..a.len()).map(|i| self.mux(sat, c, a[i], b[i])).collect()
    }

    /// Barrel shifter. `kind`: 0 = shl, 1 = lshr, 2 = ashr.
    pub fn shift(&mut self, sat: &mut Solver, a: &[Lit], b: &[Lit], kind: u8) -> Vec<Lit> {
        let n = a.len();
        let fill = if kind == 2 { a[n - 1] } else { self.fls() };
        let mut cur = a.to_vec();
        let mut overflow = Vec::new();
        for (k, &bit) in b.iter().enumerate() {
            if k < 63 && (1usize << k) < n {
                let s = 1usize << k;
                let shifted: Vec<Lit> = (0..n)
                    .map(|i| {
                        if kind == 0 {
                            if i >= s {
                                cur[i - s]
                            } else {
                                self.fls()
                            }
                        } else if i + s < n {
                            cur[i + s]
                        } else {
                            fill
                        }
                    })
                    .collect();
                cur = self.mux_bits(sat, bit, &shifted, &cur);
            } else {
                overflow.push(bit);
            }
        }
        let ov = self.or_n(sat, &overflow);
        let fills = vec![fill; n];
        self.mux_bits(sat, ov, &fills, &cur)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use sorrel_sat::SolveResult;

    fn bits_of(g: &Gates, x: u64, n: usize) -> Vec<Lit> {
        g.const_bits(&(0..n).map(|i| x >> i & 1 == 1).collect::<Vec<_>>())
    }

    fn read(sat: &Solver, bits: &[Lit]) -> u64 {
        bits.iter()
            .enumerate()
            .map(|(i, &l)| (sat.model_lit(l) as u64) << i)
            .sum()
    }

    /// Exhaustively compares 4-bit circuits with machine arithmetic by
    /// solving for the outputs with free inputs fixed by unit clauses.
    #[test]
    fn four_bit_circuits_exhaustive() {
        let n = 4;
        let mask = 15u64;
        for x in 0..16u64 {
            for y in 0..16u64 {
                let mut sat = Solver::new();
                let mut g = Gates::new(&mut sat);
                let a: Vec<Lit> = (0..n).map(|_| sat.new_var().positive()).collect();
                let b: Vec<Lit> = (0..n).map(|_| sat.new_var().positive()).collect();
                for i in 0..n {
                    sat.add_clause(&[if x >> i & 1 == 1 { a[i] } else { !a[i] }]);
                    sat.add_clause(&[if y >> i & 1 == 1 { b[i] } else { !b[i] }]);
                }
                let sum = g.add(&mut sat, &a, &b, g.fls()).0;
                let diff = g.sub(&mut sat, &a, &b);
                let prod = g.mul(&mut sat, &a, &b);
                let (q, r) = g.udivrem(&mut sat, &a, &b);
                let lt = g.ult(&mut sat, &a, &b);
                let slt = g.slt(&mut sat, &a, &b);
                let shl = g.shift(&mut sat, &a, &b, 0);
                let lshr = g.shift(&mut sat, &a, &b, 1);
                let ashr = g.shift(&mut sat, &a, &b, 2);
                let eq = g.eq(&mut sat, &a, &b);
                assert_eq!(sat.solve(&[]), SolveResult::Sat);
                assert_eq!(read(&sat, &sum), (x + y) & mask);
                assert_eq!(read(&sat, &diff), x.wrapping_sub(y) & mask);
                assert_eq!(read(&sat, &prod), (x * y) & mask);
                let (eq_q, eq_r) = x.checked_div(y).map_or((mask, x), |q| (q, x % y));
                assert_eq!(read(&sat, &q), eq_q);
                assert_eq!(read(&sat, &r), eq_r);
                assert_eq!(sat.model_lit(lt), x < y);
                let sx = ((x << 60) as i64) >> 60;
                let sy = ((y << 60) as i64) >> 60;
                assert_eq!(sat.model_lit(slt), sx < sy);
                assert_eq!(read(&sat, &shl), if y >= 4 { 0 } else { (x << y) & mask });
                assert_eq!(read(&sat, &lshr), if y >= 4 { 0 } else { x >> y });
                let ash = if y >= 4 { sx >> 3 } else { sx >> y };
                assert_eq!(read(&sat, &ashr), (ash as u64) & mask);
                assert_eq!(sat.model_lit(eq), x == y);
                let _ = bits_of(&g, 0, 1);
            }
        }
    }
}
