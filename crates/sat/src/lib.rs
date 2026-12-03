//! The SAT layer of sorrel: a CDCL solver with DPLL(T) hooks, DIMACS
//! input/output, DRAT proof logging and checking, and clause-level
//! preprocessing.

pub mod dimacs;
pub mod drat;
mod heap;
pub mod lit;
pub mod preprocess;
pub mod solver;
pub mod theory;

pub use dimacs::{parse_dimacs, write_dimacs, Cnf};
pub use drat::{check_drat, DratError, DratStats};
pub use lit::{LBool, Lit, Var};
pub use preprocess::{Preprocessor, Reconstruction};
pub use solver::{Config, RestartPolicy, SolveResult, Solver, Stats};
pub use theory::{NoTheory, Theory, TheoryCtx};
