; expect: sat
(set-logic QF_LRA)
(declare-const a Real) (declare-const b Real) (declare-const c Real)
(assert (= (+ (* (/ 1 3) a) (* (/ 2 7) b)) (/ 5 11)))
(assert (= (- a b c) 0.125))
(assert (= (* 3 c) (+ a 1)))
(check-sat)
