; expect: sat unsat
(set-logic QF_LIA)
(declare-const x Int)
(assert (= (mod x 7) 3))
(assert (= (div x 7) (- 2)))
(check-sat)
(assert (> x 0))
(check-sat)
