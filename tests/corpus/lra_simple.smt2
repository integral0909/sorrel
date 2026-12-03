; expect: sat unsat
(set-logic QF_LRA)
(declare-const x Real) (declare-const y Real)
(assert (> (+ x y) 2.5))
(assert (< (- x y) 1))
(assert (<= (* 2 y) 3))
(check-sat)
(assert (> x 3))
(check-sat)
