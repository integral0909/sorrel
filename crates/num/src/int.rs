//! Arbitrary precision signed integers.
//!
//! Values that fit in an `i64` are stored inline. Larger values use a
//! sign-magnitude representation with `u32` limbs. Every operation returns
//! a normalized value, so two equal integers always have the same
//! representation and derived equality and hashing are correct.

use crate::mag;
use std::cmp::Ordering;
use std::fmt;
use std::ops::{Add, Mul, Neg, Sub};

#[derive(Clone, PartialEq, Eq, Hash)]
pub enum Int {
    Small(i64),
    /// Never fits in an `i64`. `neg` is the sign, `mag` the magnitude.
    Big {
        neg: bool,
        mag: Vec<u32>,
    },
}

impl Default for Int {
    fn default() -> Self {
        Int::Small(0)
    }
}

impl From<i64> for Int {
    fn from(x: i64) -> Self {
        Int::Small(x)
    }
}

impl From<i32> for Int {
    fn from(x: i32) -> Self {
        Int::Small(x as i64)
    }
}

impl From<u64> for Int {
    fn from(x: u64) -> Self {
        Int::from_i128(x as i128)
    }
}

impl From<usize> for Int {
    fn from(x: usize) -> Self {
        Int::from_i128(x as i128)
    }
}

impl Int {
    pub fn zero() -> Int {
        Int::Small(0)
    }

    pub fn one() -> Int {
        Int::Small(1)
    }

    pub fn from_i128(x: i128) -> Int {
        if x >= i64::MIN as i128 && x <= i64::MAX as i128 {
            Int::Small(x as i64)
        } else {
            Int::Big {
                neg: x < 0,
                mag: mag::from_u128(x.unsigned_abs()),
            }
        }
    }

    fn from_parts(neg: bool, mag: Vec<u32>) -> Int {
        if mag.len() <= 2 {
            let m = mag::to_u128(&mag).unwrap();
            let v = if neg { -(m as i128) } else { m as i128 };
            return Int::from_i128(v);
        }
        if mag.is_empty() {
            return Int::Small(0);
        }
        Int::Big { neg, mag }
    }

    fn parts(&self) -> (bool, Vec<u32>) {
        match self {
            Int::Small(x) => (*x < 0, mag::from_u128(x.unsigned_abs() as u128)),
            Int::Big { neg, mag } => (*neg, mag.clone()),
        }
    }

    pub fn to_i64(&self) -> Option<i64> {
        match self {
            Int::Small(x) => Some(*x),
            Int::Big { .. } => None,
        }
    }

    pub fn to_i128(&self) -> Option<i128> {
        match self {
            Int::Small(x) => Some(*x as i128),
            Int::Big { neg, mag } => {
                let m = mag::to_u128(mag)?;
                if m > i128::MAX as u128 {
                    return None;
                }
                Some(if *neg { -(m as i128) } else { m as i128 })
            }
        }
    }

    pub fn is_zero(&self) -> bool {
        matches!(self, Int::Small(0))
    }

    pub fn is_one(&self) -> bool {
        matches!(self, Int::Small(1))
    }

    pub fn is_negative(&self) -> bool {
        match self {
            Int::Small(x) => *x < 0,
            Int::Big { neg, .. } => *neg,
        }
    }

    pub fn is_positive(&self) -> bool {
        !self.is_negative() && !self.is_zero()
    }

    pub fn signum(&self) -> i32 {
        if self.is_zero() {
            0
        } else if self.is_negative() {
            -1
        } else {
            1
        }
    }

    pub fn abs(&self) -> Int {
        if self.is_negative() {
            -self
        } else {
            self.clone()
        }
    }

    pub fn is_even(&self) -> bool {
        match self {
            Int::Small(x) => x % 2 == 0,
            Int::Big { mag, .. } => mag[0] % 2 == 0,
        }
    }

    /// Truncated division: the quotient rounds toward zero and the
    /// remainder has the sign of the dividend. Panics on division by zero.
    pub fn divrem_trunc(&self, other: &Int) -> (Int, Int) {
        if let (Int::Small(a), Int::Small(b)) = (self, other) {
            assert!(*b != 0, "division by zero");
            if let (Some(q), Some(r)) = (a.checked_div(*b), a.checked_rem(*b)) {
                return (Int::Small(q), Int::Small(r));
            }
        }
        let (an, am) = self.parts();
        let (bn, bm) = other.parts();
        let (q, r) = mag::divrem(&am, &bm);
        (Int::from_parts(an != bn, q), Int::from_parts(an, r))
    }

    /// Floor division: the quotient rounds toward negative infinity.
    pub fn div_floor(&self, other: &Int) -> Int {
        let (q, r) = self.divrem_trunc(other);
        if !r.is_zero() && (r.is_negative() != other.is_negative()) {
            q - Int::one()
        } else {
            q
        }
    }

    /// Euclidean division as in SMT-LIB: `self = q*other + r` with
    /// `0 <= r < |other|`.
    pub fn divrem_euclid(&self, other: &Int) -> (Int, Int) {
        let (q, r) = self.divrem_trunc(other);
        if r.is_negative() {
            if other.is_negative() {
                (q + Int::one(), r - other)
            } else {
                (q - Int::one(), r + other)
            }
        } else {
            (q, r)
        }
    }

    pub fn gcd(&self, other: &Int) -> Int {
        if let (Int::Small(a), Int::Small(b)) = (self, other) {
            let mut a = a.unsigned_abs();
            let mut b = b.unsigned_abs();
            while b != 0 {
                let t = a % b;
                a = b;
                b = t;
            }
            return Int::from_i128(a as i128);
        }
        let mut a = self.abs();
        let mut b = other.abs();
        while !b.is_zero() {
            let r = a.divrem_trunc(&b).1;
            a = b;
            b = r;
        }
        a
    }

    pub fn lcm(&self, other: &Int) -> Int {
        if self.is_zero() || other.is_zero() {
            return Int::zero();
        }
        let g = self.gcd(other);
        (self.divrem_trunc(&g).0 * other).abs()
    }

    pub fn pow2(k: usize) -> Int {
        if k < 63 {
            return Int::Small(1i64 << k);
        }
        Int::from_parts(false, mag::shl(&[1], k))
    }

    pub fn shl(&self, k: usize) -> Int {
        let (n, m) = self.parts();
        Int::from_parts(n, mag::shl(&m, k))
    }

    /// Shift right of the magnitude (requires a non-negative value).
    pub fn shr(&self, k: usize) -> Int {
        assert!(!self.is_negative());
        let (_, m) = self.parts();
        Int::from_parts(false, mag::shr(&m, k))
    }

    /// Number of bits in the magnitude.
    pub fn bit_len(&self) -> usize {
        let (_, m) = self.parts();
        mag::bit_len(&m)
    }

    /// Bit `i` of a non-negative value.
    pub fn bit(&self, i: usize) -> bool {
        assert!(!self.is_negative());
        match self {
            Int::Small(x) => i < 63 && (x >> i) & 1 == 1,
            Int::Big { mag, .. } => {
                let limb = i / 32;
                limb < mag.len() && (mag[limb] >> (i % 32)) & 1 == 1
            }
        }
    }

    /// The `width` low bits of a non-negative value, least significant first.
    pub fn to_bits(&self, width: usize) -> Vec<bool> {
        (0..width).map(|i| self.bit(i)).collect()
    }

    pub fn from_bits(bits: &[bool]) -> Int {
        let mut m = vec![0u32; bits.len().div_ceil(32)];
        for (i, &b) in bits.iter().enumerate() {
            if b {
                m[i / 32] |= 1 << (i % 32);
            }
        }
        mag::normalize(&mut m);
        Int::from_parts(false, m)
    }

    pub fn parse(s: &str) -> Option<Int> {
        let (neg, digits) = match s.strip_prefix('-') {
            Some(rest) => (true, rest),
            None => (false, s),
        };
        if digits.is_empty() || !digits.bytes().all(|b| b.is_ascii_digit()) {
            return None;
        }
        if digits.len() <= 18 {
            let v: i64 = digits.parse().ok()?;
            return Some(Int::Small(if neg { -v } else { v }));
        }
        let m = mag::from_decimal(digits)?;
        Some(Int::from_parts(neg, m))
    }

    pub fn parse_radix(digits: &str, radix: u32) -> Option<Int> {
        let mut acc = Int::zero();
        let r = Int::from(radix as i64);
        for c in digits.chars() {
            let d = c.to_digit(radix)?;
            acc = acc * &r + Int::from(d as i64);
        }
        Some(acc)
    }
}

impl Ord for Int {
    fn cmp(&self, other: &Int) -> Ordering {
        match (self, other) {
            (Int::Small(a), Int::Small(b)) => a.cmp(b),
            _ => {
                let (an, am) = self.parts();
                let (bn, bm) = other.parts();
                match (an, bn) {
                    (false, true) => Ordering::Greater,
                    (true, false) => Ordering::Less,
                    (false, false) => mag::cmp(&am, &bm),
                    (true, true) => mag::cmp(&bm, &am),
                }
            }
        }
    }
}

impl PartialOrd for Int {
    fn partial_cmp(&self, other: &Int) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

fn add_slow(a: &Int, b: &Int) -> Int {
    let (an, am) = a.parts();
    let (bn, bm) = b.parts();
    if an == bn {
        return Int::from_parts(an, mag::add(&am, &bm));
    }
    match mag::cmp(&am, &bm) {
        Ordering::Equal => Int::zero(),
        Ordering::Greater => Int::from_parts(an, mag::sub(&am, &bm)),
        Ordering::Less => Int::from_parts(bn, mag::sub(&bm, &am)),
    }
}

impl Add<&Int> for &Int {
    type Output = Int;
    fn add(self, other: &Int) -> Int {
        if let (Int::Small(a), Int::Small(b)) = (self, other) {
            if let Some(s) = a.checked_add(*b) {
                return Int::Small(s);
            }
        }
        add_slow(self, other)
    }
}

impl Sub<&Int> for &Int {
    type Output = Int;
    fn sub(self, other: &Int) -> Int {
        if let (Int::Small(a), Int::Small(b)) = (self, other) {
            if let Some(s) = a.checked_sub(*b) {
                return Int::Small(s);
            }
        }
        add_slow(self, &-other)
    }
}

impl Mul<&Int> for &Int {
    type Output = Int;
    fn mul(self, other: &Int) -> Int {
        if let (Int::Small(a), Int::Small(b)) = (self, other) {
            if let Some(s) = a.checked_mul(*b) {
                return Int::Small(s);
            }
            return Int::from_i128(*a as i128 * *b as i128);
        }
        let (an, am) = self.parts();
        let (bn, bm) = other.parts();
        Int::from_parts(an != bn, mag::mul(&am, &bm))
    }
}

impl Neg for &Int {
    type Output = Int;
    fn neg(self) -> Int {
        match self {
            Int::Small(x) => match x.checked_neg() {
                Some(n) => Int::Small(n),
                None => Int::from_i128(-(*x as i128)),
            },
            Int::Big { neg, mag } => Int::from_parts(!neg, mag.clone()),
        }
    }
}

impl Neg for Int {
    type Output = Int;
    fn neg(self) -> Int {
        -&self
    }
}

macro_rules! forward_binop {
    ($tr:ident, $m:ident) => {
        impl $tr<Int> for Int {
            type Output = Int;
            fn $m(self, o: Int) -> Int {
                (&self).$m(&o)
            }
        }
        impl $tr<&Int> for Int {
            type Output = Int;
            fn $m(self, o: &Int) -> Int {
                (&self).$m(o)
            }
        }
        impl $tr<Int> for &Int {
            type Output = Int;
            fn $m(self, o: Int) -> Int {
                self.$m(&o)
            }
        }
    };
}
forward_binop!(Add, add);
forward_binop!(Sub, sub);
forward_binop!(Mul, mul);

impl fmt::Display for Int {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Int::Small(x) => write!(f, "{}", x),
            Int::Big { neg, mag } => {
                if *neg {
                    write!(f, "-")?;
                }
                write!(f, "{}", mag::to_decimal(mag))
            }
        }
    }
}

impl fmt::Debug for Int {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{}", self)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn rng(state: &mut u64) -> u64 {
        *state ^= *state << 13;
        *state ^= *state >> 7;
        *state ^= *state << 17;
        *state
    }

    fn rand_i128(s: &mut u64) -> i128 {
        let bits = rng(s) % 120;
        let v = ((rng(s) as u128) << 64 | rng(s) as u128) >> (127 - bits);
        let v = v as i128;
        if rng(s) % 2 == 0 {
            -v
        } else {
            v
        }
    }

    #[test]
    fn matches_i128_arithmetic() {
        let mut s = 99u64;
        for _ in 0..20000 {
            let a = rand_i128(&mut s) >> 2;
            let b = rand_i128(&mut s) >> 2;
            let ia = Int::from_i128(a);
            let ib = Int::from_i128(b);
            assert_eq!((&ia + &ib).to_i128(), Some(a + b));
            assert_eq!((&ia - &ib).to_i128(), Some(a - b));
            assert_eq!(ia.cmp(&ib), a.cmp(&b));
            if b != 0 {
                let (q, r) = ia.divrem_trunc(&ib);
                assert_eq!(q.to_i128(), Some(a / b));
                assert_eq!(r.to_i128(), Some(a % b));
                let (q, r) = ia.divrem_euclid(&ib);
                assert_eq!(q.to_i128(), Some(a.div_euclid(b)));
                assert_eq!(r.to_i128(), Some(a.rem_euclid(b)));
            }
            let sa = a >> 64;
            let sb = b >> 64;
            assert_eq!(
                (Int::from_i128(sa) * Int::from_i128(sb)).to_i128(),
                Some(sa * sb)
            );
            assert_eq!(ia.to_string(), a.to_string());
            assert_eq!(Int::parse(&a.to_string()).unwrap(), ia);
        }
    }

    #[test]
    fn big_products_and_gcd() {
        let a = Int::parse("123456789012345678901234567890").unwrap();
        let b = Int::parse("987654321098765432109876543210").unwrap();
        let p = &a * &b;
        assert_eq!(
            p.to_string(),
            "121932631137021795226185032733622923332237463801111263526900"
        );
        assert_eq!(p.divrem_trunc(&a), (b.clone(), Int::zero()));
        assert_eq!(a.gcd(&b).to_string(), "9000000000900000000090");
        assert_eq!(
            Int::pow2(100).to_string(),
            "1267650600228229401496703205376"
        );
        assert_eq!(Int::from(i64::MIN).abs().to_string(), "9223372036854775808");
    }

    #[test]
    fn bits() {
        let x = Int::parse_radix("1011", 2).unwrap();
        assert_eq!(x, Int::from(11));
        assert_eq!(x.to_bits(5), vec![true, true, false, true, false]);
        assert_eq!(Int::from_bits(&x.to_bits(5)), x);
        let big = Int::pow2(80) - Int::one();
        assert_eq!(big.bit_len(), 80);
        assert_eq!(Int::from_bits(&big.to_bits(80)), big);
        assert_eq!(Int::parse_radix("ff", 16).unwrap(), Int::from(255));
    }
}
