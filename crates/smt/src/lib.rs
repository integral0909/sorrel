//! The SMT layer of sorrel.
//!
//! Pipeline: SMT-LIB text is parsed ([`sexp`], [`smtlib`]) into
//! hash-consed terms ([`term`]), simplified and preprocessed
//! ([`rewrite`]), and encoded ([`encode`]) into a CDCL SAT solver with a
//! theory manager ([`combine`]) for EUF ([`euf`]) and linear arithmetic
//! ([`arith`]). Bit-vectors are bit-blasted ([`bitblast`]). Models are
//! evaluated independently of the solver ([`model`]).

pub mod arith;
pub mod bitblast;
pub mod combine;
pub mod encode;
pub mod euf;
pub mod fuzz;
pub mod model;
pub mod rewrite;
pub mod sexp;
pub mod smtlib;
pub mod solve;
pub mod term;

pub use model::{Model, Value};
pub use smtlib::Frontend;
pub use solve::{check_model, check_sat, Answer, Outcome, SolverConfig};
pub use term::{Op, Sort, TermId, TermManager};
