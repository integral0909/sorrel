//! End-to-end SAT tests: random 3-SAT against a brute-force solver,
//! structured unsatisfiable families, assumptions and preprocessing.
//! Every UNSAT answer is checked with the DRAT checker.

use sorrel_sat::{
    check_drat, Cnf, Config, Lit, Preprocessor, RestartPolicy, SolveResult, Solver, Var,
};
use std::cell::RefCell;
use std::io::Write;
use std::rc::Rc;

#[derive(Clone, Default)]
struct SharedBuf(Rc<RefCell<Vec<u8>>>);

impl Write for SharedBuf {
    fn write(&mut self, b: &[u8]) -> std::io::Result<usize> {
        self.0.borrow_mut().extend_from_slice(b);
        Ok(b.len())
    }
    fn flush(&mut self) -> std::io::Result<()> {
        Ok(())
    }
}

struct Rng(u64);

impl Rng {
    fn next(&mut self) -> u64 {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        self.0
    }
    fn below(&mut self, n: u64) -> u64 {
        self.next() % n
    }
}

fn random_3sat(rng: &mut Rng, n: usize, m: usize) -> Cnf {
    let mut clauses = Vec::new();
    for _ in 0..m {
        let mut c: Vec<Lit> = Vec::new();
        while c.len() < 3 {
            let v = rng.below(n as u64) as u32;
            if c.iter().any(|l| l.var().0 == v) {
                continue;
            }
            c.push(Var(v).lit(rng.below(2) == 0));
        }
        clauses.push(c);
    }
    Cnf {
        num_vars: n,
        clauses,
    }
}

fn eval(cnf: &Cnf, m: &[bool]) -> bool {
    cnf.clauses
        .iter()
        .all(|c| c.iter().any(|l| m[l.var().index()] == l.is_positive()))
}

fn brute_force(cnf: &Cnf, assumptions: &[Lit]) -> bool {
    let n = cnf.num_vars;
    assert!(n <= 22);
    'outer: for bits in 0u64..(1u64 << n) {
        let m: Vec<bool> = (0..n).map(|i| bits >> i & 1 == 1).collect();
        for a in assumptions {
            if m[a.var().index()] != a.is_positive() {
                continue 'outer;
            }
        }
        if eval(cnf, &m) {
            return true;
        }
    }
    false
}

fn proof_text(buf: &SharedBuf) -> String {
    String::from_utf8(buf.0.borrow().clone()).unwrap()
}

/// Solves with proof logging; checks the model or the DRAT proof.
fn solve_checked(cnf: &Cnf, config: Config) -> SolveResult {
    let mut s = Solver::with_config(config);
    let buf = SharedBuf::default();
    s.set_proof(Box::new(buf.clone()));
    s.ensure_vars(cnf.num_vars);
    for c in &cnf.clauses {
        s.add_clause(c);
    }
    let r = s.solve(&[]);
    match r {
        SolveResult::Sat => {
            let m: Vec<bool> = (0..cnf.num_vars)
                .map(|i| s.model_lit(Var(i as u32).positive()))
                .collect();
            assert!(eval(cnf, &m), "model does not satisfy formula");
        }
        SolveResult::Unsat => {
            s.take_proof();
            let proof = proof_text(&buf);
            if let Err(e) = check_drat(cnf, &proof) {
                panic!("DRAT check failed: {}", e);
            }
        }
        SolveResult::Unknown => panic!("unexpected unknown"),
    }
    r
}

#[test]
fn random_3sat_matches_brute_force() {
    let mut rng = Rng(0x5eed_1234);
    let mut counts = [0usize; 2];
    for round in 0..400 {
        let n = 5 + (round % 14);
        let m = (n as f64 * 4.26).round() as usize;
        let cnf = random_3sat(&mut rng, n, m);
        let expected = brute_force(&cnf, &[]);
        let cfg = Config {
            restart: if round % 2 == 0 {
                RestartPolicy::Glucose
            } else {
                RestartPolicy::Luby
            },
            ..Config::default()
        };
        let got = solve_checked(&cnf, cfg);
        assert_eq!(got == SolveResult::Sat, expected, "round {}", round);
        counts[expected as usize] += 1;
    }
    assert!(counts[0] > 50 && counts[1] > 50, "{:?}", counts);
}

#[test]
fn larger_random_3sat_with_proofs() {
    let mut rng = Rng(42);
    let mut unsat = 0;
    for round in 0..30 {
        let n = 60 + 2 * round;
        let cnf = random_3sat(&mut rng, n, (n as f64 * 4.3) as usize);
        let cfg = Config {
            reduce_first: 300,
            reduce_inc: 100,
            ..Config::default()
        };
        if solve_checked(&cnf, cfg) == SolveResult::Unsat {
            unsat += 1;
        }
    }
    assert!(unsat > 5);
}

fn pigeonhole(holes: usize) -> Cnf {
    let pigeons = holes + 1;
    let var = |p: usize, h: usize| Var((p * holes + h) as u32);
    let mut clauses = Vec::new();
    for p in 0..pigeons {
        clauses.push((0..holes).map(|h| var(p, h).positive()).collect());
    }
    for h in 0..holes {
        for p in 0..pigeons {
            for q in p + 1..pigeons {
                clauses.push(vec![var(p, h).negative(), var(q, h).negative()]);
            }
        }
    }
    Cnf {
        num_vars: pigeons * holes,
        clauses,
    }
}

#[test]
fn pigeonhole_is_unsat_with_checked_proof() {
    for holes in 2..=7 {
        assert_eq!(
            solve_checked(&pigeonhole(holes), Config::default()),
            SolveResult::Unsat
        );
    }
}

/// XOR constraints around a cycle with odd total parity (Tseitin formula).
fn parity_cycle(n: usize) -> Cnf {
    let mut clauses = Vec::new();
    // Edge variables e_i between node i and i+1; node i: e_{i-1} xor e_i = c_i.
    for i in 0..n {
        let a = Var(((i + n - 1) % n) as u32);
        let b = Var(i as u32);
        let charge = i == 0;
        if charge {
            clauses.push(vec![a.positive(), b.positive()]);
            clauses.push(vec![a.negative(), b.negative()]);
        } else {
            clauses.push(vec![a.positive(), b.negative()]);
            clauses.push(vec![a.negative(), b.positive()]);
        }
    }
    Cnf {
        num_vars: n,
        clauses,
    }
}

#[test]
fn parity_and_ordering_families() {
    for n in [3, 8, 31, 64] {
        assert_eq!(
            solve_checked(&parity_cycle(n), Config::default()),
            SolveResult::Unsat
        );
    }
    // Ordering principle on n elements: a total strict order has a minimum.
    for n in 3..=6 {
        let idx = |i: usize, j: usize| Var((i * n + j) as u32);
        let mut clauses = Vec::new();
        for i in 0..n {
            clauses.push(vec![idx(i, i).negative()]);
            for j in 0..n {
                if i != j {
                    clauses.push(vec![idx(i, j).negative(), idx(j, i).negative()]);
                    clauses.push(vec![idx(i, j).positive(), idx(j, i).positive()]);
                    for k in 0..n {
                        if k != i && k != j {
                            clauses.push(vec![
                                idx(i, j).negative(),
                                idx(j, k).negative(),
                                idx(i, k).positive(),
                            ]);
                        }
                    }
                }
            }
            // i is not minimal: some j < i.
            clauses.push(
                (0..n)
                    .filter(|&j| j != i)
                    .map(|j| idx(j, i).positive())
                    .collect(),
            );
        }
        let cnf = Cnf {
            num_vars: n * n,
            clauses,
        };
        assert_eq!(solve_checked(&cnf, Config::default()), SolveResult::Unsat);
    }
}

#[test]
fn assumptions_match_brute_force_and_cores_are_unsat() {
    let mut rng = Rng(777);
    for round in 0..300 {
        let n = 6 + round % 8;
        let cnf = random_3sat(&mut rng, n, (n as f64 * 3.5) as usize);
        let mut s = Solver::new();
        s.ensure_vars(n);
        for c in &cnf.clauses {
            s.add_clause(c);
        }
        // Several incremental calls on one solver.
        for _ in 0..4 {
            let k = 1 + rng.below(4) as usize;
            let mut assumptions = Vec::new();
            for _ in 0..k {
                let v = Var(rng.below(n as u64) as u32);
                if assumptions.iter().any(|l: &Lit| l.var() == v) {
                    continue;
                }
                assumptions.push(v.lit(rng.below(2) == 0));
            }
            let expected = brute_force(&cnf, &assumptions);
            let r = s.solve(&assumptions);
            assert_eq!(r == SolveResult::Sat, expected);
            if r == SolveResult::Sat {
                for a in &assumptions {
                    assert!(s.model_lit(*a));
                }
            } else if s.is_ok() {
                let core = s.unsat_core().to_vec();
                assert!(core.iter().all(|c| assumptions.contains(c)));
                assert!(!brute_force(&cnf, &core), "core is satisfiable");
            }
        }
    }
}

#[test]
fn preprocessing_preserves_answers_and_proofs() {
    let mut rng = Rng(31337);
    for round in 0..150 {
        let n = 8 + round % 10;
        let cnf = random_3sat(&mut rng, n, (n as f64 * 4.2) as usize);
        let expected = brute_force(&cnf, &[]);
        let mut proof = String::new();
        let (simp, rec, _) = Preprocessor::new(&cnf, &[], Some(&mut proof)).run();
        let mut s = Solver::new();
        let buf = SharedBuf::default();
        s.set_proof(Box::new(buf.clone()));
        s.ensure_vars(simp.num_vars);
        for c in &simp.clauses {
            s.add_clause(c);
        }
        let r = s.solve(&[]);
        assert_eq!(r == SolveResult::Sat, expected, "round {}", round);
        if r == SolveResult::Sat {
            let mut m: Vec<bool> = (0..n)
                .map(|i| s.model_lit(Var(i as u32).positive()))
                .collect();
            rec.extend(&mut m);
            assert!(eval(&cnf, &m), "extended model invalid in round {}", round);
        } else {
            s.take_proof();
            proof.push_str(&proof_text(&buf));
            check_drat(&cnf, &proof).unwrap();
        }
    }
}
