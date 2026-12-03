; expect: unsat sat
; Swapping two elements twice gives back the same array.
(set-logic QF_ALIA)
(declare-const a (Array Int Int))
(declare-const i Int) (declare-const j Int)
(define-fun swap ((m (Array Int Int)) (x Int) (y Int)) (Array Int Int)
  (store (store m x (select m y)) y (select m x)))
(push 1)
(assert (not (= (swap (swap a i j) i j) a)))
(check-sat)
(pop 1)
(assert (not (= (swap a i j) a)))
(assert (> (select a i) (+ (select a j) 3)))
(check-sat)
