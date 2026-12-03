# sorrel internals

This document explains how sorrel works, in the order a problem flows
through it. File names refer to the workspace crates.

## Numbers (`crates/num`)

All arithmetic in the solver is exact. `Int` is an integer that stays in
an `i64` while it fits and moves to a vector of 32-bit limbs when an
operation overflows. Division uses Knuth's algorithm D. `Rational` keeps
a numerator and a positive denominator in lowest terms. When both parts
are small, operations run on `i128` and reduce with a binary GCD; only
results that do not fit fall back to the big-integer path.

## SAT core (`crates/sat`)

### Search

`solver.rs` is a CDCL solver in the MiniSat tradition:

- **Propagation** uses two watched literals per clause. Each watch also
  stores a *blocker*, another literal of the clause. If the blocker is
  true the clause is skipped without touching its memory.
- **Decisions** use VSIDS: variables in recent conflicts get their
  activity bumped, and the bump grows over time so that old activity
  decays. A binary heap keeps the most active free variable on top.
  The chosen variable gets its *saved phase*, the value it had when it
  was last unassigned.
- **Learning** derives the first-UIP clause. Literals whose reasons are
  already implied by the rest of the clause are removed by recursive
  minimization (the "abstract level" filter from MiniSat avoids most
  useless work).
- **Clause database reduction** runs after 2000 conflicts and then at a
  slowly growing interval. Learned clauses with LBD (number of distinct
  decision levels) at most 2 are kept forever. Of the others, the half
  with the highest LBD and lowest activity is deleted, except clauses
  that are currently reasons.
- **Restarts** are glucose-style by default: a fast and a slow moving
  average of learned-clause LBD are kept, and the solver restarts when
  the fast average is more than 15% above the slow one. A Luby schedule
  is available as an option.

### Assumptions and cores

`solve(&assumptions)` places each assumption on its own decision level
before normal decisions. If an assumption is found false, the solver
walks back through the implication graph (MiniSat's `analyzeFinal`) and
reports the assumptions responsible as the unsat core. The solver stays
usable for further calls with different assumptions.

### Proofs

With `set_proof`, every learned clause is written in DRAT text format,
every deleted clause as a `d` line, and the empty clause at the end.

`drat.rs` checks such proofs with **backward checking**:

1. Replay the proof forward to know which clauses are active at each
   step, until the empty clause.
2. Check that unit propagation on the final formula gives a conflict,
   and mark the clauses that took part in it.
3. Walk the proof backwards. Deletions are undone. A lemma that is not
   marked is skipped. A marked lemma must be RUP (assigning its negation
   and propagating gives a conflict); the clauses used are marked. If
   RUP fails, RAT on the first literal is tried.

Only lemmas that matter are checked, which is the point of going
backwards.

### Preprocessing

`preprocess.rs` works on the clause list before it is loaded:

- **Subsumption**: a clause that contains another clause is removed.
- **Strengthening** (self-subsuming resolution): if `C ∨ l` and
  `C ∨ D ∨ ¬l` both exist, `¬l` is removed from the second clause.
- **Bounded variable elimination**: a variable is eliminated by
  replacing all clauses that contain it by their non-tautological
  resolvents, if that does not increase the number of clauses.

All steps are logged as DRAT additions and deletions, so a proof for
the simplified formula plus the preprocessing log is a proof for the
original formula. Removed clauses go on a reconstruction stack; after a
model is found, the stack is replayed backwards and each eliminated
variable is flipped if one of its clauses is false.

Preprocessing is used for DIMACS input only, and runs once before
search (it is not interleaved with search).

### The theory interface

`theory.rs` defines the DPLL(T) hook. The SAT solver tells the theory:

- `push_level` / `backtrack(level)` when decision levels open and close,
- `assert_lits(lits)` with every newly assigned literal,
- `final_check` when all variables are assigned.

The theory answers through a `TheoryCtx`: propagate a literal, report a
conflict clause, add a lemma, ask for new variables, or suggest a phase
for a variable. Propagated literals are explained lazily: only when
conflict analysis needs a reason does the solver call `explain(lit)`,
and it then stores the explanation as a regular (deletable) clause.
Lemmas may use fresh variables and arrive at any decision level; the
solver backjumps as needed so the watch invariants hold.

## SMT layer (`crates/smt`)

### Terms

`term.rs` stores terms in a hash-consing table: building the same
operator over the same arguments returns the same `TermId`. Each term
knows its sort. Construction checks argument sorts.

### Frontend

`sexp.rs` reads S-expressions (iteratively, so very deep input does not
overflow the stack). `smtlib.rs` interprets commands. `define-fun` with
parameters is stored as a macro and expanded at each use. `push`/`pop`
open and close scopes of declarations and assertions. Each `check-sat`
solves the current assertion stack from scratch; incremental SMT
solving is not implemented (the SAT core itself is incremental).
Named assertions become assumptions when `:produce-unsat-cores` is on,
so the SAT core's final conflict gives the unsat core.

Integer terms are promoted to real ones where a real is expected, as
z3 does.

### Simplification and preprocessing

`rewrite.rs` has two passes.

The *simplifier* rewrites bottom-up: Boolean identities, flattening of
`and`/`or`, complementary literals, `ite` with constant parts, `=>` and
`xor` into `or` and equality, `distinct` into pairwise disequalities,
`>=`/`>` into `<=`/`<`, sums and products with constants merged.
Any operator applied only to constants is folded by calling the model
evaluator, so constant folding and model checking share one definition
of each operator.

The *preprocessor* removes what the theories do not handle directly:

- term-level `ite` of a non-Boolean, non-bit-vector sort is replaced by
  a fresh constant `k` plus the definition `(ite c (= k a) (= k b))`
  (ite lifting);
- `abs x` becomes an `ite`, which is then lifted;
- `div` and `mod` by a constant `k` become fresh `q` and `r` with
  `x = k*q + r` and `0 <= r <= |k|-1`.

Arithmetic normalization happens during encoding (next section).

### Encoding

`encode.rs` turns Boolean structure into clauses with the Tseitin
transformation. Gates (`bitblast.rs`) fold constants and share
structurally equal AND and XOR gates.

- **Arithmetic atoms.** Both sides of a comparison are turned into a
  linear form `sum(a_i * x_i) + c`. The constraint is normalized: if all
  variables are integers, coefficients are scaled to coprime integers
  and strict inequalities become non-strict ones with a rounded bound;
  otherwise the first coefficient is scaled to 1. The sign is fixed so
  the first coefficient is positive. Every distinct normalized left-hand
  side gets one slack variable, so `x - y <= 3` and `2y - 2x >= -7`
  share an atom family. Equalities become the conjunction of two
  bounds. Multiplying two non-constant terms is reported as
  unsupported.
- **EUF atoms.** Uninterpreted function applications become nodes in the
  congruence closure. A Boolean-valued application is a node plus a SAT
  variable that is true exactly when the node equals the special `true`
  node.
- **Bit-vectors** are bit-blasted into gates: ripple-carry adders,
  shift-and-add multipliers, restoring division (which gives the
  SMT-LIB results for division by zero without special cases), barrel
  shifters, and comparisons through subtraction carries. Signed
  division and remainder are built from unsigned division on absolute
  values, following the SMT-LIB definitions.

### EUF: congruence closure

`euf.rs` follows Nieuwenhuis and Oliveras. Nodes form a union-find with
explicit class lists (so class members can be relabeled and the change
undone). Each class keeps a use list of parent applications. A
signature table maps `(function, argument roots)` to a node; when a
merge changes a signature and it collides with another node, the two
applications are congruent and are merged too.

A *proof forest* records why nodes were merged. Merging `a` and `b`
first re-roots `a`'s tree and then links `a` to `b` with the reason (a
literal, or a congruence between two applications). To explain
`a = b`, the solver walks from both nodes to their nearest common
ancestor and collects the reasons on the path, explaining congruence
edges recursively through argument pairs.

Every change (merges, proof-forest pointers, signature-table entries,
disequalities) is put on an undo trail, so backtracking restores the
exact earlier state.

Equality atoms are propagated as soon as their two sides end up in the
same class. Disequalities are checked on every merge.

### Linear arithmetic: simplex

`arith.rs` is the general simplex of Dutertre and de Moura. The tableau
holds rows `basic = sum(coeff * nonbasic)`. Each variable has a value
and optional lower and upper bounds, each bound tagged with the literal
that asserted it. Strict bounds use a symbolic infinitesimal: values are
pairs `c + k*δ`.

- Asserting a bound on a nonbasic variable moves the variable into the
  bound and updates the basic variables.
- `check()` repairs basic variables that violate a bound, choosing
  pivots by Bland's rule (smallest index), which guarantees termination.
  When a basic variable cannot be repaired, its row and the bounds of
  the row's variables form the conflict explanation.
- Only bounds are undone on backtracking. The tableau and the values
  stay, because they still satisfy all rows and the (now looser) bounds.
- **Bound propagation**: when a bound changes, atoms on the same
  variable that it implies are propagated. In addition, short rows that
  contain a variable whose bound changed are used to derive implied
  bounds for every variable of the row from the bounds of the others,
  and implied atoms are propagated with those bounds as explanation.
- For the model, δ is replaced by a small enough positive rational. The
  value is shrunk further if two shared terms with different symbolic
  values would get the same number.

### Integer arithmetic

On a complete assignment the integer variables are checked for integral
values. If one is fractional:

- Usually the solver **branches**: it adds the atoms `x <= floor(v)` and
  `x >= floor(v) + 1` with a clause that one of them holds, and suggests
  the phase that rounds `v` to the nearer integer.
- Every third time it first tries a **Gomory mixed-integer cut** from
  the variable's tableau row. This needs every nonbasic variable in the
  row to sit at one of its bounds. The cut is expressed over original
  variables (slack variables are expanded), turned into an atom, and
  added as the lemma "these bounds imply the cut". Cuts with very large
  coefficients are dropped.

Branch and bound does not terminate on every unbounded problem; a
timeout is the only safeguard.

### Arrays

Arrays are handled by eager instantiation after encoding:

- for every store `store(a, i, v)`: `select(store(a,i,v), i) = v`, and for
  every other index term `j` of the same sort:
  `i = j ∨ select(store(a,i,v), j) = select(a, j)`;
- for every array equality `a = b`, a fresh index `k` and the clause
  `a = b ∨ select(a,k) ≠ select(b,k)` (extensionality);
- a `select` node for every array term at every index term, so the
  model can be read from the congruence classes.

This is complete for the supported fragment but grows with
(arrays × indices), so large array problems are slow. Arrays over
bit-vectors, nested arrays, and constant arrays are not supported.

### Theory combination

`combine.rs` dispatches literals to EUF and arithmetic and combines
them. A *shared term* is an arithmetic term that also appears inside
EUF (as an argument or result of an uninterpreted function, or as an
array index or element). Each shared term has an EUF node and an
arithmetic variable.

Combination is model based. On a complete assignment, shared terms are
grouped by their arithmetic value and by their EUF class. For every
pair that agrees on one but not the other, the manager creates an
equality atom `e` with the permanent definition
`e <-> (x - y <= 0 and x - y >= 0)` and registers `e` with EUF. The SAT
search then decides `e`, and both theories react. Since there are
finitely many pairs, this ends.

### Models and model checking

`model.rs` builds values for declared symbols: SAT values for Booleans,
simplex values for numbers, bit patterns for bit-vectors, class numbers
for uninterpreted sorts, finite tables for functions and arrays.

The same file contains an evaluator that implements every operator's
SMT-LIB semantics directly on values. After every `sat` answer, in
debug builds, in all tests, and with `--check-model`, sorrel evaluates
each **original** assertion (before simplification) under the model. A
false assertion turns the answer into `unknown` with an "internal error"
reason, and the test suites treat that as a failure. This check is
independent of the encoding, so it also catches bugs in simplification
and preprocessing.

## Testing

- Unit tests sit next to the code in every module.
- `crates/sat/tests/sat_families.rs`: random 3-SAT near the phase
  transition against a brute-force solver, pigeonhole, parity and
  ordering families, assumptions and cores against brute force, and
  preprocessing. Every UNSAT answer is checked with the DRAT checker.
- `crates/smt/tests/corpus.rs` runs `tests/corpus/*.smt2`, whose first
  line lists the expected answers.
- `crates/smt/tests/fuzz.rs` generates random scripts for QF_UF,
  QF_LRA, QF_LIA, QF_BV, QF_UFLRA, QF_UFLIA and QF_ALIA. With z3 on the
  PATH, answers are compared; without it, the test only checks that
  sorrel answers and that every model passes the model check.
