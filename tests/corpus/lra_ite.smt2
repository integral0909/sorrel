; expect: sat unsat
(set-logic QF_LRA)
(declare-const x Real) (declare-const b Bool)
(assert (= (ite b (+ x 1) (- x 1)) 0))
(assert (> x 0))
(check-sat)
(assert (not b))
(assert (< x 1))
(check-sat)
