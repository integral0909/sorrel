; expect: sat unsat
(set-logic QF_LIA)
(declare-const x Int) (declare-const y Int)
(assert (= (abs x) 5))
(assert (= (abs y) (+ x 1)))
(check-sat)
(assert (< x 0))
(check-sat)
