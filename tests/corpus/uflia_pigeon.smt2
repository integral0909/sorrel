; expect: unsat
; f maps {1,2,3} injectively into {1,2}: impossible.
(set-logic QF_UFLIA)
(declare-fun f (Int) Int)
(assert (and (<= 1 (f 1)) (<= (f 1) 2)))
(assert (and (<= 1 (f 2)) (<= (f 2) 2)))
(assert (and (<= 1 (f 3)) (<= (f 3) 2)))
(assert (distinct (f 1) (f 2) (f 3)))
(check-sat)
