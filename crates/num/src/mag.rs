//! Unsigned magnitude arithmetic on little-endian `u32` limb vectors.
//!
//! All functions take and return normalized magnitudes: no trailing zero
//! limbs, and zero is the empty vector.

use std::cmp::Ordering;

pub(crate) fn normalize(v: &mut Vec<u32>) {
    while let Some(&0) = v.last() {
        v.pop();
    }
}

pub(crate) fn from_u128(mut x: u128) -> Vec<u32> {
    let mut v = Vec::new();
    while x != 0 {
        v.push(x as u32);
        x >>= 32;
    }
    v
}

pub(crate) fn to_u128(a: &[u32]) -> Option<u128> {
    if a.len() > 4 {
        return None;
    }
    let mut x: u128 = 0;
    for (i, &l) in a.iter().enumerate() {
        x |= (l as u128) << (32 * i);
    }
    Some(x)
}

pub(crate) fn cmp(a: &[u32], b: &[u32]) -> Ordering {
    if a.len() != b.len() {
        return a.len().cmp(&b.len());
    }
    for i in (0..a.len()).rev() {
        match a[i].cmp(&b[i]) {
            Ordering::Equal => continue,
            o => return o,
        }
    }
    Ordering::Equal
}

pub(crate) fn add(a: &[u32], b: &[u32]) -> Vec<u32> {
    let (a, b) = if a.len() >= b.len() { (a, b) } else { (b, a) };
    let mut out = Vec::with_capacity(a.len() + 1);
    let mut carry = 0u64;
    for i in 0..a.len() {
        let s = a[i] as u64 + if i < b.len() { b[i] as u64 } else { 0 } + carry;
        out.push(s as u32);
        carry = s >> 32;
    }
    if carry != 0 {
        out.push(carry as u32);
    }
    out
}

/// Computes `a - b`; requires `a >= b`.
pub(crate) fn sub(a: &[u32], b: &[u32]) -> Vec<u32> {
    debug_assert!(cmp(a, b) != Ordering::Less);
    let mut out = Vec::with_capacity(a.len());
    let mut borrow = 0i64;
    for i in 0..a.len() {
        let mut d = a[i] as i64 - borrow - if i < b.len() { b[i] as i64 } else { 0 };
        if d < 0 {
            d += 1 << 32;
            borrow = 1;
        } else {
            borrow = 0;
        }
        out.push(d as u32);
    }
    debug_assert_eq!(borrow, 0);
    normalize(&mut out);
    out
}

pub(crate) fn mul(a: &[u32], b: &[u32]) -> Vec<u32> {
    if a.is_empty() || b.is_empty() {
        return Vec::new();
    }
    let mut out = vec![0u32; a.len() + b.len()];
    for (i, &x) in a.iter().enumerate() {
        let mut carry = 0u64;
        let x = x as u64;
        for (j, &y) in b.iter().enumerate() {
            let t = x * y as u64 + out[i + j] as u64 + carry;
            out[i + j] = t as u32;
            carry = t >> 32;
        }
        let mut k = i + b.len();
        while carry != 0 {
            let t = out[k] as u64 + carry;
            out[k] = t as u32;
            carry = t >> 32;
            k += 1;
        }
    }
    normalize(&mut out);
    out
}

pub(crate) fn shl(a: &[u32], bits: usize) -> Vec<u32> {
    if a.is_empty() {
        return Vec::new();
    }
    let limbs = bits / 32;
    let s = bits % 32;
    let mut out = vec![0u32; limbs];
    if s == 0 {
        out.extend_from_slice(a);
    } else {
        let mut carry = 0u32;
        for &x in a {
            out.push((x << s) | carry);
            carry = x >> (32 - s);
        }
        if carry != 0 {
            out.push(carry);
        }
    }
    out
}

pub(crate) fn shr(a: &[u32], bits: usize) -> Vec<u32> {
    let limbs = bits / 32;
    if limbs >= a.len() {
        return Vec::new();
    }
    let s = bits % 32;
    let src = &a[limbs..];
    let mut out = Vec::with_capacity(src.len());
    if s == 0 {
        out.extend_from_slice(src);
    } else {
        for i in 0..src.len() {
            let hi = if i + 1 < src.len() {
                src[i + 1] << (32 - s)
            } else {
                0
            };
            out.push((src[i] >> s) | hi);
        }
    }
    normalize(&mut out);
    out
}

fn divrem_small(a: &[u32], d: u32) -> (Vec<u32>, u32) {
    let mut q = vec![0u32; a.len()];
    let mut r = 0u64;
    for i in (0..a.len()).rev() {
        let cur = (r << 32) | a[i] as u64;
        q[i] = (cur / d as u64) as u32;
        r = cur % d as u64;
    }
    normalize(&mut q);
    (q, r as u32)
}

/// Truncated division of magnitudes. Panics if `b` is zero.
pub(crate) fn divrem(a: &[u32], b: &[u32]) -> (Vec<u32>, Vec<u32>) {
    assert!(!b.is_empty(), "division by zero");
    if cmp(a, b) == Ordering::Less {
        return (Vec::new(), a.to_vec());
    }
    if b.len() == 1 {
        let (q, r) = divrem_small(a, b[0]);
        let r = if r == 0 { Vec::new() } else { vec![r] };
        return (q, r);
    }
    // Knuth algorithm D, following the presentation in Hacker's Delight.
    let n = b.len();
    let m = a.len() - n;
    let s = b[n - 1].leading_zeros() as usize;
    let vn = shl(b, s);
    debug_assert_eq!(vn.len(), n);
    let mut un = shl(a, s);
    un.resize(a.len() + 1, 0);
    let mut q = vec![0u32; m + 1];
    let base: u64 = 1 << 32;
    for j in (0..=m).rev() {
        let num = ((un[j + n] as u64) << 32) | un[j + n - 1] as u64;
        let mut qhat = num / vn[n - 1] as u64;
        let mut rhat = num % vn[n - 1] as u64;
        while qhat >= base || qhat * vn[n - 2] as u64 > ((rhat << 32) | un[j + n - 2] as u64) {
            qhat -= 1;
            rhat += vn[n - 1] as u64;
            if rhat >= base {
                break;
            }
        }
        let mut k: i64 = 0;
        for i in 0..n {
            let p = qhat * vn[i] as u64;
            let t = un[i + j] as i64 - k - (p & 0xFFFF_FFFF) as i64;
            un[i + j] = t as u32;
            k = (p >> 32) as i64 - (t >> 32);
        }
        let t = un[j + n] as i64 - k;
        un[j + n] = t as u32;
        if t < 0 {
            q[j] = (qhat - 1) as u32;
            let mut c = 0u64;
            for i in 0..n {
                let t = un[i + j] as u64 + vn[i] as u64 + c;
                un[i + j] = t as u32;
                c = t >> 32;
            }
            un[j + n] = un[j + n].wrapping_add(c as u32);
        } else {
            q[j] = qhat as u32;
        }
    }
    normalize(&mut q);
    un.truncate(n);
    normalize(&mut un);
    let r = shr(&un, s);
    (q, r)
}

pub(crate) fn bit_len(a: &[u32]) -> usize {
    match a.last() {
        None => 0,
        Some(&top) => (a.len() - 1) * 32 + (32 - top.leading_zeros() as usize),
    }
}

pub(crate) fn to_decimal(a: &[u32]) -> String {
    if a.is_empty() {
        return "0".to_string();
    }
    let mut chunks = Vec::new();
    let mut cur = a.to_vec();
    while !cur.is_empty() {
        let (q, r) = divrem_small(&cur, 1_000_000_000);
        chunks.push(r);
        cur = q;
    }
    let mut s = chunks.last().unwrap().to_string();
    for c in chunks.iter().rev().skip(1) {
        s.push_str(&format!("{:09}", c));
    }
    s
}

pub(crate) fn from_decimal(s: &str) -> Option<Vec<u32>> {
    if s.is_empty() || !s.bytes().all(|b| b.is_ascii_digit()) {
        return None;
    }
    let mut out: Vec<u32> = Vec::new();
    let bytes = s.as_bytes();
    let mut i = 0;
    while i < bytes.len() {
        let end = (i + 9).min(bytes.len());
        let chunk: u32 = s[i..end].parse().ok()?;
        let scale = 10u32.pow((end - i) as u32);
        // out = out * scale + chunk
        let mut carry = chunk as u64;
        for limb in out.iter_mut() {
            let t = *limb as u64 * scale as u64 + carry;
            *limb = t as u32;
            carry = t >> 32;
        }
        if carry != 0 {
            out.push(carry as u32);
        }
        i = end;
    }
    normalize(&mut out);
    Some(out)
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

    fn rand_mag(state: &mut u64, max_limbs: usize) -> Vec<u32> {
        let n = (rng(state) as usize) % (max_limbs + 1);
        let mut v: Vec<u32> = (0..n).map(|_| rng(state) as u32).collect();
        // Make some limbs extreme to hit edge cases in division.
        if n > 0 && rng(state) % 3 == 0 {
            v[n - 1] = u32::MAX;
        }
        normalize(&mut v);
        v
    }

    #[test]
    fn divrem_identity_random() {
        let mut s = 0x1234_5678_9abc_def1u64;
        for _ in 0..3000 {
            let a = rand_mag(&mut s, 9);
            let mut b = rand_mag(&mut s, 5);
            if b.is_empty() {
                b = vec![1];
            }
            let (q, r) = divrem(&a, &b);
            assert_eq!(cmp(&r, &b), Ordering::Less);
            let back = add(&mul(&q, &b), &r);
            assert_eq!(back, a);
        }
    }

    #[test]
    fn decimal_round_trip() {
        let mut s = 77u64;
        for _ in 0..500 {
            let a = rand_mag(&mut s, 6);
            let d = to_decimal(&a);
            assert_eq!(from_decimal(&d).unwrap(), a);
        }
        assert_eq!(
            to_decimal(&from_decimal("1000000000000").unwrap()),
            "1000000000000"
        );
    }

    #[test]
    fn shifts() {
        let a = from_u128(0xdead_beef_1234_5678_9abc);
        for k in 0..70 {
            assert_eq!(shr(&shl(&a, k), k), a);
        }
        assert_eq!(bit_len(&from_u128(1)), 1);
        assert_eq!(bit_len(&from_u128(1 << 40)), 41);
    }
}
