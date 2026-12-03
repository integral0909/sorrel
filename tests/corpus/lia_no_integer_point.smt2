; expect: unsat
; 3x + 3y = 2 has rational but no integer solutions.
(set-logic QF_LIA)
(declare-const x Int) (declare-const y Int)
(assert (= (+ (* 3 x) (* 3 y)) 2))
(check-sat)
