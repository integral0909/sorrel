; expect: sat unsat
(set-logic QF_LIA)
(define-fun max2 ((a Int) (b Int)) Int (ite (>= a b) a b))
(declare-const x Int) (declare-const y Int)
(assert (= (max2 x y) 7))
(assert (< x 7))
(check-sat)
(assert (< y 7))
(check-sat)
