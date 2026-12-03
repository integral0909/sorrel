; expect: sat unsat
(set-logic QF_LRA)
(declare-const x Real) (declare-const y Real)
(assert (< 0 x))
(assert (< x y))
(assert (< y (/ 1 1000)))
(check-sat)
(assert (<= y x))
(check-sat)
