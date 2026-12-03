//! The top-level solving procedure: simplify, preprocess, encode, run
//! CDCL(T), then build and check a model.

use crate::encode::Encoder;
use crate::model::{Model, Value};
use crate::rewrite::{Preprocessor, Simplifier};
use crate::term::{TermId, TermManager};
use sorrel_sat::SolveResult;
use std::collections::HashMap;
use std::time::{Duration, Instant};

#[derive(Clone, Debug)]
pub struct SolverConfig {
    pub timeout: Option<Duration>,
    /// Evaluate every assertion under the model before answering `sat`.
    pub check_model: bool,
}

impl Default for SolverConfig {
    fn default() -> SolverConfig {
        SolverConfig {
            timeout: None,
            check_model: cfg!(debug_assertions),
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Answer {
    Sat,
    Unsat,
    Unknown,
}

impl Answer {
    pub fn as_str(&self) -> &'static str {
        match self {
            Answer::Sat => "sat",
            Answer::Unsat => "unsat",
            Answer::Unknown => "unknown",
        }
    }
}

#[derive(Clone, Debug)]
pub struct Outcome {
    pub answer: Answer,
    pub model: Option<Model>,
    /// Indices into the assumption list that form an unsat core.
    pub core: Vec<usize>,
    /// Why the answer is `unknown`.
    pub reason: Option<String>,
    pub stats: Vec<(String, String)>,
}

impl Outcome {
    fn unknown(reason: String) -> Outcome {
        Outcome {
            answer: Answer::Unknown,
            model: None,
            core: Vec::new(),
            reason: Some(reason),
            stats: Vec::new(),
        }
    }
}

/// Checks that every term evaluates to true under the model.
pub fn check_model(tm: &TermManager, model: &Model, terms: &[TermId]) -> Result<(), String> {
    let mut memo = HashMap::new();
    for (i, &t) in terms.iter().enumerate() {
        match model.eval_memo(tm, t, &mut memo) {
            Ok(Value::Bool(true)) => {}
            Ok(v) => {
                return Err(format!(
                    "assertion {} evaluates to {:?} under the model: {}",
                    i,
                    v,
                    short(&tm.display(t))
                ))
            }
            Err(e) => return Err(format!("assertion {} cannot be evaluated: {}", i, e)),
        }
    }
    Ok(())
}

fn short(s: &str) -> String {
    if s.len() > 200 {
        format!("{}...", &s[..200])
    } else {
        s.to_string()
    }
}

/// Decides the conjunction of `assertions` and `assumptions`. The unsat
/// core (if any) refers to positions in `assumptions`.
pub fn check_sat(
    tm: &mut TermManager,
    assertions: &[TermId],
    assumptions: &[TermId],
    cfg: &SolverConfig,
) -> Outcome {
    let start = Instant::now();
    let deadline = cfg.timeout.map(|d| start + d);
    let mut simp = Simplifier::new();
    let mut pre = Preprocessor::new();
    let mut prep = |tm: &mut TermManager, t: TermId| -> Result<TermId, String> {
        let s = simp.simplify(tm, t);
        let p = pre.run(tm, s)?;
        Ok(p)
    };
    let mut goals = Vec::new();
    for &a in assertions {
        match prep(tm, a) {
            Ok(t) => goals.push(t),
            Err(e) => return Outcome::unknown(e),
        }
    }
    let mut assume = Vec::new();
    for &a in assumptions {
        match prep(tm, a) {
            Ok(t) => assume.push(t),
            Err(e) => return Outcome::unknown(e),
        }
    }
    // Definitions introduced by preprocessing (they may need more of it).
    let mut defs = std::mem::take(&mut pre.extra);
    let mut guard = 0;
    while !defs.is_empty() {
        guard += 1;
        if guard > 1000 {
            return Outcome::unknown("preprocessing did not terminate".into());
        }
        for d in std::mem::take(&mut defs) {
            let s = simp.simplify(tm, d);
            match pre.run(tm, s) {
                Ok(t) => goals.push(t),
                Err(e) => return Outcome::unknown(e),
            }
        }
        defs = std::mem::take(&mut pre.extra);
    }
    let mut enc = Encoder::new();
    let all: Vec<TermId> = goals.iter().chain(assume.iter()).copied().collect();
    enc.scan(tm, &all);
    for &g in &goals {
        if let Err(e) = enc.assert_term(tm, g) {
            return Outcome::unknown(e);
        }
    }
    let mut lits = Vec::new();
    for &a in &assume {
        match enc.lit(tm, a) {
            Ok(l) => lits.push(l),
            Err(e) => return Outcome::unknown(e),
        }
    }
    if let Err(e) = enc.encode_arrays(tm) {
        return Outcome::unknown(e);
    }
    let encode_time = start.elapsed();
    enc.sat.set_deadline(deadline);
    let r = enc.sat.solve_with(&mut enc.th, &lits);
    let st = &enc.sat.stats;
    let mut stats = vec![
        (
            "encode-time".to_string(),
            format!("{:.3}", encode_time.as_secs_f64()),
        ),
        (
            "total-time".to_string(),
            format!("{:.3}", start.elapsed().as_secs_f64()),
        ),
        ("sat-vars".to_string(), enc.sat.num_vars().to_string()),
        ("sat-clauses".to_string(), enc.sat.num_clauses().to_string()),
        ("conflicts".to_string(), st.conflicts.to_string()),
        ("decisions".to_string(), st.decisions.to_string()),
        ("propagations".to_string(), st.propagations.to_string()),
        ("restarts".to_string(), st.restarts.to_string()),
        (
            "theory-propagations".to_string(),
            st.theory_propagations.to_string(),
        ),
        (
            "theory-conflicts".to_string(),
            st.theory_conflicts.to_string(),
        ),
        ("final-checks".to_string(), st.final_checks.to_string()),
        ("gates".to_string(), enc.gates.gates.to_string()),
    ];
    if enc.uses_arith {
        let a = &enc.th.arith.stats;
        stats.push(("simplex-pivots".into(), a.pivots.to_string()));
        stats.push(("bound-propagations".into(), a.bound_props.to_string()));
        stats.push(("lia-branches".into(), a.branches.to_string()));
        stats.push(("lia-cuts".into(), a.cuts.to_string()));
    }
    if enc.uses_euf {
        stats.push(("euf-merges".into(), enc.th.euf.merges.to_string()));
        stats.push((
            "shared-equalities".into(),
            enc.th.stats.shared_eqs.to_string(),
        ));
    }
    match r {
        SolveResult::Sat => {
            let model = enc.build_model(tm);
            if cfg.check_model {
                let mut originals: Vec<TermId> = assertions.to_vec();
                originals.extend_from_slice(assumptions);
                if let Err(e) = check_model(tm, &model, &originals) {
                    let mut o =
                        Outcome::unknown(format!("internal error: model check failed: {}", e));
                    o.stats = stats;
                    return o;
                }
            }
            Outcome {
                answer: Answer::Sat,
                model: Some(model),
                core: Vec::new(),
                reason: None,
                stats,
            }
        }
        SolveResult::Unsat => {
            let core_lits = enc.sat.unsat_core().to_vec();
            let mut core = Vec::new();
            for (i, l) in lits.iter().enumerate() {
                if core_lits.contains(l) && !core.iter().any(|&j: &usize| lits[j] == *l) {
                    core.push(i);
                }
            }
            Outcome {
                answer: Answer::Unsat,
                model: None,
                core,
                reason: None,
                stats,
            }
        }
        SolveResult::Unknown => {
            let mut o = Outcome::unknown("timeout".into());
            o.stats = stats;
            o
        }
    }
}
