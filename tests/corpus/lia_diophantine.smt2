; expect: sat unsat
(set-logic QF_LIA)
(declare-const x Int) (declare-const y Int)
(assert (= (+ (* 3 x) (* 5 y)) 7))
(assert (> x 10))
(assert (< y 0))
(check-sat)
(assert (= (* 2 x) (+ (* 4 y) 1)))
(check-sat)
