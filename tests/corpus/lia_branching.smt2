; expect: unsat
; The relaxation is feasible but the box contains no integer point.
(set-logic QF_LIA)
(declare-const x Int) (declare-const y Int)
(assert (>= (- (* 2 x) (* 2 y)) 1))
(assert (<= (- (* 2 x) (* 2 y)) 1))
(check-sat)
