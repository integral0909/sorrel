; expect: sat unsat
(set-logic QF_BV)
(declare-const x (_ BitVec 8)) (declare-const y (_ BitVec 8))
(assert (= (bvmul x y) #x2a))
(assert (bvugt x #x03))
(assert (bvugt y #x03))
(check-sat)
(assert (= x y))
(check-sat)
