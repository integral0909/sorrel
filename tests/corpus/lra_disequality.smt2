; expect: sat unsat
(set-logic QF_LRA)
(declare-const x Real)
(assert (>= x 1))
(assert (<= x 2))
(assert (distinct x 1 2 1.5))
(check-sat)
(assert (<= x 1))
(check-sat)
