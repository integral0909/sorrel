# sorrel

sorrel is an SMT solver written in Rust with no dependencies outside the
standard library. It reads SMT-LIB 2.6 scripts and DIMACS CNF files. It
has its own CDCL SAT solver with DRAT proofs, a congruence closure for
uninterpreted functions, a simplex solver over exact rationals for
linear arithmetic, branch and bound with Gomory cuts for integers,
bit-blasting for bit-vectors, and eager instantiation for arrays.

It is a small solver (about 11k lines of Rust plus 1.5k lines of tests), not a replacement for
z3 or cvc5. See [Performance](#performance) for how far it is from z3.

```smt2
; example.smt2
(set-logic QF_UFLIA)
(declare-fun f (Int) Int)
(declare-const x Int)
(declare-const y Int)
(assert (= (+ (* 3 x) (* 5 y)) 7))
(assert (> x 10))
(assert (= (f x) (f y)))
(assert (not (= (f (+ y 1)) (f x))))
(check-sat)
(get-model)
```

```
$ sorrel example.smt2
sat
(
  (define-fun f ((x!0 Int)) Int (ite (= x!0 14) (- 1) (ite (= x!0 (- 7)) (- 1) (ite (= x!0 (- 6)) 0 (- 1)))))
  (define-fun x () Int 14)
  (define-fun y () Int (- 7))
)
```

## Usage

```
cargo build --release
target/release/sorrel [options] <file.smt2 | file.cnf>
target/release/sorrel drat-check <file.cnf> <proof.drat>
```

| option | meaning |
|---|---|
| `--proof <file>` | write a DRAT proof (DIMACS input only) |
| `--stats` | print statistics (to stderr for SMT-LIB, as `c` lines for DIMACS) |
| `--timeout <secs>` | stop and answer `unknown` after this time |
| `--check-model` | evaluate every assertion under the model before answering `sat` (always on in debug builds) |
| `--no-preprocess` | skip clause preprocessing for DIMACS input |

DIMACS output follows the SAT competition format (`s SATISFIABLE` and
`v` lines, exit code 10 or 20). `drat-check` prints `s VERIFIED` or
`s NOT VERIFIED`.

Supported SMT-LIB commands: `set-logic`, `set-option`, `set-info`,
`get-info`, `declare-sort` (arity 0), `define-sort` (no parameters),
`declare-fun`, `declare-const`, `define-fun`, `push`, `pop`, `assert`,
`check-sat`, `check-sat-assuming`, `get-model`, `get-value`,
`get-unsat-core` (with `:produce-unsat-cores` and `:named`),
`get-assertions`, `echo`, `reset`, `reset-assertions`, `exit`. Terms
may use `let`, `ite`, `distinct`, `=>`, `xor` and `(! t :named n)`.

## Supported logics

| logic | theories | notes |
|---|---|---|
| QF_UF | EUF | uninterpreted sorts and functions |
| QF_LRA | linear real arithmetic | exact rationals, strict bounds |
| QF_LIA | linear integer arithmetic | `div`, `mod` and `abs` with constant divisors |
| QF_BV | bit-vectors | all standard operations, eager bit-blasting |
| QF_UFLRA, QF_UFLIA | EUF + arithmetic | model-based theory combination |
| QF_AX, QF_ALIA | arrays (+ arithmetic) | eager instantiation; no constant arrays, no bit-vector indices |

The logic given by `set-logic` is recorded but not enforced: any mix of
the theories above is accepted. Not supported: quantifiers, nonlinear
arithmetic (`*` of two variables, division by a variable), `to_int`,
`is_int`, datatypes, strings, floating point, uninterpreted functions
over bit-vectors.

## Architecture

```
   .smt2 ──> sexp ──> smtlib frontend ──> terms (hash-consed)
                                              │
                                     simplify + preprocess
                                  (ite lifting, div/mod, abs)
                                              │
                                           encode
                     ┌───────────────┬────────┴─────┬──────────────┐
                 Tseitin         bit-blast     linear atoms     EUF nodes
                     └───────┬───────┘              │              │
                             v                      v              v
   .cnf ──> preprocess ──> CDCL SAT core <──> theory manager ──> EUF
            (BVE, subsumption)   │   DPLL(T)   (combination)  ──> simplex + LIA
                                 │                            ──> arrays (eager)
                          DRAT proof ──> drat-check
                                 │
                       model ──> evaluator (model check)
```

| crate | contents |
|---|---|
| `sorrel-num` | arbitrary precision integers and rationals |
| `sorrel-sat` | CDCL solver, DIMACS, DRAT writer and backward checker, preprocessing, theory interface |
| `sorrel-smt` | terms, SMT-LIB parser and frontend, simplifier, encoder, bit-blaster, EUF, simplex, theory combination, models, fuzz generator |
| `sorrel-cli` | the `sorrel` binary |
| `sorrel-bench` | benchmark generator and runner (not published) |

[docs/internals.md](docs/internals.md) explains each part in more detail.

## How correctness is checked

- **DRAT proofs.** For DIMACS input, `--proof` writes a DRAT proof that
  covers both preprocessing and search. sorrel has its own backward
  DRAT checker (`sorrel drat-check`). In the test suite every UNSAT
  answer of the SAT solver is checked with it: random 3-SAT near the
  phase transition, pigeonhole, parity and ordering formulas.
- **Brute force.** Random 3-SAT instances with up to 18 variables, with
  and without assumptions, are compared against exhaustive search.
  Unsat cores are checked to be unsatisfiable.
- **Model checking.** After every `sat` answer in tests and debug
  builds (and with `--check-model`), every original assertion is
  evaluated under the model by an evaluator that implements the
  SMT-LIB semantics independently of the solver. A failure is reported
  as an internal error.
- **Differential fuzzing.** `crates/smt/tests/fuzz.rs` generates random
  scripts for QF_UF, QF_LRA, QF_LIA, QF_BV, QF_UFLRA, QF_UFLIA and
  QF_ALIA, with `push`/`pop` and `check-sat-assuming`. When `z3` is on
  the PATH every answer is compared with z3's; otherwise the test still
  checks models. CI runs 300 scripts per logic against z3.
- **Regression corpus.** `tests/corpus/*.smt2` holds hand-written
  scripts with their expected answers (checked against z3 when they
  were written).

```
cargo test --workspace                       # everything, 40 fuzz scripts per logic
SORREL_FUZZ_CASES=500 cargo test --release -p sorrel-smt --test fuzz -- --nocapture
```

## Performance

Measured on an Apple M1 laptop (16 GB) with `sorrel-bench`, release
build, against z3 4.15.4 on the same files. Times are wall-clock
seconds from a single run each, with a 60 second limit. Files are
generated by `sorrel-bench gen bench/files` (deterministic seeds) and
the table by `sorrel-bench run bench/files --timeout 60`.

| file | answer | sorrel (s) | z3 (s) |
|---|---|---:|---:|
| rand3sat_n200_s1.cnf | sat | 0.25 | 0.23 |
| rand3sat_n200_s2.cnf | unsat | 0.20 | 0.17 |
| rand3sat_n200_s3.cnf | sat | 0.06 | 0.09 |
| rand3sat_n250_s1.cnf | sat | 0.18 | 0.06 |
| rand3sat_n250_s2.cnf | sat | 6.38 | 3.09 |
| rand3sat_n250_s3.cnf | unsat | 8.76 | 14.95 |
| rand3sat_n300_s1.cnf | sat | 38.71 | 11.17 |
| rand3sat_n300_s2.cnf | sat | 22.75 | 9.09 |
| rand3sat_n300_s3.cnf | unsat | 11.83 | 28.73 |
| php_7.cnf | unsat | 0.06 | 0.04 |
| php_8.cnf | unsat | 0.30 | 0.16 |
| php_9.cnf | unsat | 4.11 | 1.03 |
| lra_sched_j10.smt2 | unsat | 0.01 | 0.03 |
| lra_sched_j14.smt2 | unsat | 0.01 | 0.02 |
| lra_sched_j18.smt2 | unsat | 0.02 | 0.02 |
| lra_sched_j22.smt2 | unsat | 1.11 | 0.07 |
| lra_sched_j30.smt2 | unsat | 1.94 | 0.47 |
| bv_add_identity_32.smt2 | unsat | 0.38 | 0.05 |
| bv_add_identity_64.smt2 | unsat | 0.02 | 0.05 |
| bv_factor_16.smt2 | sat | 0.02 | 0.05 |
| bv_factor_20.smt2 | sat | 1.11 | 1.76 |
| bv_factor_prime_16.smt2 | unsat | 0.01 | 0.03 |
| bv_divrem_8.smt2 | unsat | 0.44 | 0.13 |
| bv_divrem_12.smt2 | unsat | 45.81 | 7.45 |
| bv_divrem_16.smt2 | (both time out) | >60 | >60 |

The families: random 3-SAT at clause/variable ratio 4.26; pigeonhole
with n+1 pigeons and n holes; job scheduling over the reals with
disjunctive machine constraints (all generated instances happen to be
unsat); bit-vector factoring, an addition identity, and the
`udiv`/`urem` identity.

In short: on random 3-SAT sorrel is within a small factor of z3 and
faster on the three unsat instances; z3 is clearly faster on
pigeonhole, on the larger scheduling problems, and on bit-vector
division. The numbers are from one machine and one run; treat
differences below 2x as noise.

DRAT proofs from these runs check with `sorrel drat-check`: for
example `rand3sat_n250_s3.cnf` produced a 14 MB proof with 138,793
lemmas, checked in 44 s.

## Status

What works and is tested is listed above. Known limits:

- Each `check-sat` solves the assertion stack from scratch. The SAT
  core is incremental, but the SMT layer does not reuse work between
  calls.
- The simplex uses Bland's rule throughout and has no presolve, so it
  needs many pivots on larger problems.
- Branch and bound can run forever on unbounded integer problems; only
  `--timeout` stops it.
- Array instantiation is eager and quadratic in the number of array
  terms and index terms.
- Preprocessing (BVE, subsumption) runs once before search and only for
  DIMACS input; there is no inprocessing.
- Theory lemmas are not part of DRAT proofs, so proofs exist only for
  pure SAT input.

## Roadmap

1. Quantifiers with E-matching on top of the congruence closure.
2. Nonlinear real arithmetic (NRA), starting with incremental
   linearization.
3. Strings and sequences.
4. Proof certificates for theory lemmas (EUF and Farkas lemmas for LRA),
   so SMT answers can be checked like SAT answers.
5. A parallel portfolio of SAT configurations with clause sharing.

## License

MIT. See [LICENSE](LICENSE).
