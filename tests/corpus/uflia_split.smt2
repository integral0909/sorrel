; expect: sat unsat
(set-logic QF_UFLIA)
(declare-fun g (Int) Int)
(declare-const x Int)
(assert (>= x 0)) (assert (<= x 1))
(assert (not (= (g x) (g 0))))
(check-sat)
(assert (not (= (g x) (g 1))))
(check-sat)
