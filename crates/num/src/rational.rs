//! Exact rational numbers built on [`Int`].
//!
//! A rational is always stored in lowest terms with a positive
//! denominator, so derived equality and hashing are structural.

use crate::Int;
use std::cmp::Ordering;
use std::fmt;
use std::ops::{Add, Div, Mul, Neg, Sub};

#[derive(Clone, PartialEq, Eq, Hash)]
pub struct Rational {
    num: Int,
    den: Int,
}

fn gcd_u64(mut a: u64, mut b: u64) -> u64 {
    if a == 0 {
        return b;
    }
    if b == 0 {
        return a;
    }
    let shift = (a | b).trailing_zeros();
    a >>= a.trailing_zeros();
    loop {
        b >>= b.trailing_zeros();
        if a > b {
            std::mem::swap(&mut a, &mut b);
        }
        b -= a;
        if b == 0 {
            return a << shift;
        }
    }
}

fn gcd_u128(mut a: u128, mut b: u128) -> u128 {
    if a <= u64::MAX as u128 && b <= u64::MAX as u128 {
        return gcd_u64(a as u64, b as u64) as u128;
    }
    while b != 0 {
        let t = a % b;
        a = b;
        b = t;
        if a <= u64::MAX as u128 && b <= u64::MAX as u128 {
            return gcd_u64(a as u64, b as u64) as u128;
        }
    }
    a
}

impl Default for Rational {
    fn default() -> Rational {
        Rational::zero()
    }
}

impl Rational {
    pub fn zero() -> Rational {
        Rational {
            num: Int::zero(),
            den: Int::one(),
        }
    }

    pub fn one() -> Rational {
        Rational::from_int(Int::one())
    }

    pub fn from_int(n: Int) -> Rational {
        Rational {
            num: n,
            den: Int::one(),
        }
    }

    pub fn from_i64(n: i64) -> Rational {
        Rational::from_int(Int::from(n))
    }

    /// Builds `n/d` in lowest terms. Panics if `d` is zero.
    pub fn new(n: Int, d: Int) -> Rational {
        assert!(!d.is_zero(), "zero denominator");
        if let (Some(a), Some(b)) = (n.to_i128(), d.to_i128()) {
            return Rational::from_i128_parts(a, b);
        }
        let g = n.gcd(&d);
        let (mut n, mut d) = (n.divrem_trunc(&g).0, d.divrem_trunc(&g).0);
        if d.is_negative() {
            n = -n;
            d = -d;
        }
        Rational { num: n, den: d }
    }

    pub fn from_i128_parts(n: i128, d: i128) -> Rational {
        assert!(d != 0, "zero denominator");
        if n == i128::MIN || d == i128::MIN {
            return Rational::new_slow(Int::from_i128(n), Int::from_i128(d));
        }
        if d == 1 {
            return Rational {
                num: Int::from_i128(n),
                den: Int::one(),
            };
        }
        let g = gcd_u128(n.unsigned_abs(), d.unsigned_abs()) as i128;
        let (mut n, mut d) = if g == 1 {
            (n, d)
        } else if let (Ok(n64), Ok(d64), Ok(g64)) =
            (i64::try_from(n), i64::try_from(d), i64::try_from(g))
        {
            ((n64 / g64) as i128, (d64 / g64) as i128)
        } else {
            (n / g, d / g)
        };
        if d < 0 {
            n = -n;
            d = -d;
        }
        Rational {
            num: Int::from_i128(n),
            den: Int::from_i128(d),
        }
    }

    fn new_slow(n: Int, d: Int) -> Rational {
        let g = n.gcd(&d);
        let (mut n, mut d) = (n.divrem_trunc(&g).0, d.divrem_trunc(&g).0);
        if d.is_negative() {
            n = -n;
            d = -d;
        }
        Rational { num: n, den: d }
    }

    pub fn numer(&self) -> &Int {
        &self.num
    }

    pub fn denom(&self) -> &Int {
        &self.den
    }

    pub fn is_zero(&self) -> bool {
        self.num.is_zero()
    }

    pub fn is_one(&self) -> bool {
        self.num.is_one() && self.den.is_one()
    }

    pub fn is_integer(&self) -> bool {
        self.den.is_one()
    }

    pub fn is_negative(&self) -> bool {
        self.num.is_negative()
    }

    pub fn is_positive(&self) -> bool {
        self.num.is_positive()
    }

    pub fn signum(&self) -> i32 {
        self.num.signum()
    }

    pub fn abs(&self) -> Rational {
        if self.is_negative() {
            -self
        } else {
            self.clone()
        }
    }

    pub fn recip(&self) -> Rational {
        Rational::new(self.den.clone(), self.num.clone())
    }

    pub fn floor(&self) -> Int {
        self.num.div_floor(&self.den)
    }

    pub fn ceil(&self) -> Int {
        -((-&self.num).div_floor(&self.den))
    }

    /// Fractional part `self - floor(self)`, always in `[0, 1)`.
    pub fn fract(&self) -> Rational {
        self - &Rational::from_int(self.floor())
    }

    /// Parses an integer, a decimal such as `2.50`, or a fraction `3/4`.
    pub fn parse(s: &str) -> Option<Rational> {
        if let Some((a, b)) = s.split_once('/') {
            let n = Int::parse(a)?;
            let d = Int::parse(b)?;
            if d.is_zero() {
                return None;
            }
            return Some(Rational::new(n, d));
        }
        if let Some((ip, fp)) = s.split_once('.') {
            let neg = ip.starts_with('-');
            let ip_digits = ip.trim_start_matches('-');
            let all = format!("{}{}", ip_digits, fp);
            let n = Int::parse(if all.is_empty() { "0" } else { &all })?;
            let d = Int::parse(&format!("1{}", "0".repeat(fp.len())))?;
            let r = Rational::new(n, d);
            return Some(if neg { -r } else { r });
        }
        Int::parse(s).map(Rational::from_int)
    }

    fn small(&self) -> Option<(i128, i128)> {
        match (&self.num, &self.den) {
            (Int::Small(a), Int::Small(b)) => Some((*a as i128, *b as i128)),
            _ => None,
        }
    }
}

impl From<i64> for Rational {
    fn from(x: i64) -> Rational {
        Rational::from_i64(x)
    }
}

impl From<Int> for Rational {
    fn from(x: Int) -> Rational {
        Rational::from_int(x)
    }
}

impl Ord for Rational {
    fn cmp(&self, other: &Rational) -> Ordering {
        if let (Some((a, b)), Some((c, d))) = (self.small(), other.small()) {
            return (a * d).cmp(&(c * b));
        }
        (&self.num * &other.den).cmp(&(&other.num * &self.den))
    }
}

impl PartialOrd for Rational {
    fn partial_cmp(&self, other: &Rational) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

impl Add<&Rational> for &Rational {
    type Output = Rational;
    fn add(self, o: &Rational) -> Rational {
        if let (Some((a, b)), Some((c, d))) = (self.small(), o.small()) {
            if b == d {
                return Rational::from_i128_parts(a + c, b);
            }
            return Rational::from_i128_parts(a * d + c * b, b * d);
        }
        if self.den == o.den {
            return Rational::new(&self.num + &o.num, self.den.clone());
        }
        Rational::new(&self.num * &o.den + &o.num * &self.den, &self.den * &o.den)
    }
}

impl Sub<&Rational> for &Rational {
    type Output = Rational;
    fn sub(self, o: &Rational) -> Rational {
        if let (Some((a, b)), Some((c, d))) = (self.small(), o.small()) {
            if b == d {
                return Rational::from_i128_parts(a - c, b);
            }
            return Rational::from_i128_parts(a * d - c * b, b * d);
        }
        self + &(-o)
    }
}

impl Mul<&Rational> for &Rational {
    type Output = Rational;
    fn mul(self, o: &Rational) -> Rational {
        if let (Some((a, b)), Some((c, d))) = (self.small(), o.small()) {
            return Rational::from_i128_parts(a * c, b * d);
        }
        Rational::new(&self.num * &o.num, &self.den * &o.den)
    }
}

impl Div<&Rational> for &Rational {
    type Output = Rational;
    fn div(self, o: &Rational) -> Rational {
        assert!(!o.is_zero(), "division by zero");
        if let (Some((a, b)), Some((c, d))) = (self.small(), o.small()) {
            return Rational::from_i128_parts(a * d, b * c);
        }
        Rational::new(&self.num * &o.den, &self.den * &o.num)
    }
}

impl Neg for &Rational {
    type Output = Rational;
    fn neg(self) -> Rational {
        Rational {
            num: -&self.num,
            den: self.den.clone(),
        }
    }
}

impl Neg for Rational {
    type Output = Rational;
    fn neg(self) -> Rational {
        -&self
    }
}

macro_rules! forward_binop {
    ($tr:ident, $m:ident) => {
        impl $tr<Rational> for Rational {
            type Output = Rational;
            fn $m(self, o: Rational) -> Rational {
                (&self).$m(&o)
            }
        }
        impl $tr<&Rational> for Rational {
            type Output = Rational;
            fn $m(self, o: &Rational) -> Rational {
                (&self).$m(o)
            }
        }
        impl $tr<Rational> for &Rational {
            type Output = Rational;
            fn $m(self, o: Rational) -> Rational {
                self.$m(&o)
            }
        }
    };
}
forward_binop!(Add, add);
forward_binop!(Sub, sub);
forward_binop!(Mul, mul);
forward_binop!(Div, div);

impl fmt::Display for Rational {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        if self.den.is_one() {
            write!(f, "{}", self.num)
        } else {
            write!(f, "{}/{}", self.num, self.den)
        }
    }
}

impl fmt::Debug for Rational {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{}", self)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn q(a: i64, b: i64) -> Rational {
        Rational::new(Int::from(a), Int::from(b))
    }

    #[test]
    fn basic_ops() {
        assert_eq!(q(1, 2) + q(1, 3), q(5, 6));
        assert_eq!(q(1, 2) - q(1, 3), q(1, 6));
        assert_eq!(q(2, 3) * q(3, 4), q(1, 2));
        assert_eq!(q(2, 3) / q(4, 3), q(1, 2));
        assert_eq!(q(-4, -8), q(1, 2));
        assert_eq!(q(3, -6), q(-1, 2));
        assert!(q(1, 3) < q(1, 2));
        assert!(q(-1, 2) < q(-1, 3));
        assert_eq!(q(7, 2).floor(), Int::from(3));
        assert_eq!(q(-7, 2).floor(), Int::from(-4));
        assert_eq!(q(7, 2).ceil(), Int::from(4));
        assert_eq!(q(-7, 2).ceil(), Int::from(-3));
        assert_eq!(q(-7, 2).fract(), q(1, 2));
        assert_eq!(q(6, 2).to_string(), "3");
        assert_eq!(q(-1, 3).to_string(), "-1/3");
    }

    #[test]
    fn parsing() {
        assert_eq!(Rational::parse("2.50").unwrap(), q(5, 2));
        assert_eq!(Rational::parse("-0.25").unwrap(), q(-1, 4));
        assert_eq!(Rational::parse("3/9").unwrap(), q(1, 3));
        assert_eq!(Rational::parse("17").unwrap(), q(17, 1));
        assert!(Rational::parse("1/0").is_none());
        assert!(Rational::parse("x").is_none());
    }

    #[test]
    fn overflow_promotes_to_big() {
        let big = Rational::from_i64(i64::MAX);
        let sq = &big * &big;
        assert_eq!(sq.to_string(), "85070591730234615847396907784232501249");
        let back = &sq / &big;
        assert_eq!(back, big);
        let tiny = Rational::new(Int::one(), Int::from(i64::MAX));
        let t2 = &tiny * &tiny;
        assert_eq!(&t2 * &sq, Rational::one());
        assert!((&t2 + &t2) > t2);
    }

    #[test]
    fn random_field_laws() {
        let mut s = 12345u64;
        let mut next = || {
            s ^= s << 13;
            s ^= s >> 7;
            s ^= s << 17;
            (s % 2001) as i64 - 1000
        };
        for _ in 0..3000 {
            let a = q(next(), next().abs() + 1);
            let b = q(next(), next().abs() + 1);
            let c = q(next(), next().abs() + 1);
            assert_eq!(&(&a + &b) * &c, &(&a * &c) + &(&b * &c));
            assert_eq!(&(&a - &b) + &b, a);
            if !b.is_zero() {
                assert_eq!(&(&a / &b) * &b, a);
            }
        }
    }
}
