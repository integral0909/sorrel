; expect: sat unsat
(set-logic QF_UFLRA)
(declare-fun f (Real) Real)
(declare-const x Real) (declare-const y Real)
(assert (= (f x) 1)) (assert (= (f y) 2))
(assert (>= x 0)) (assert (<= x 1)) (assert (>= y 0)) (assert (<= y 1))
(check-sat)
(assert (= (+ x y) (* 2 x)))
(check-sat)
