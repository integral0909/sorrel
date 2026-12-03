//! Arbitrary precision integers ([`Int`]) and exact rationals
//! ([`Rational`]) used by the sorrel SMT solver.
//!
//! Small values are kept inline in machine words and only spill to a
//! heap-allocated limb vector when an operation overflows.

mod int;
mod mag;
mod rational;

pub use int::Int;
pub use rational::Rational;
