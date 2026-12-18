import Fast24
namespace C24Far
open C3Rows SnakeCross3PortColor C3Sat C3Extra
set_option maxRecDepth 40000
set_option maxHeartbeats 600000000
def p31_0 : List Key := [(120821280666584203, 0, 10, 38), (120821280666584203, 0, 38, 10)]
theorem checked31_0 : p31_0.all (fun (_,x,y,z) => !possible 120821280666584203 x y z) = true := by decide +kernel
def p31_1 : List Key := [(120821280666584203, 10, 0, 22), (120821280666584203, 10, 22, 0)]
theorem checked31_1 : p31_1.all (fun (_,x,y,z) => !possible 120821280666584203 x y z) = true := by decide +kernel
def p31_2 : List Key := [(120821280666584203, 22, 10, 38), (120821280666584203, 22, 38, 10)]
theorem checked31_2 : p31_2.all (fun (_,x,y,z) => !possible 120821280666584203 x y z) = true := by decide +kernel
def p31_3 : List Key := [(120821280666584203, 38, 0, 22), (120821280666584203, 38, 22, 0)]
theorem checked31_3 : p31_3.all (fun (_,x,y,z) => !possible 120821280666584203 x y z) = true := by decide +kernel
theorem pass31 : accepted 120821280666584203 120752767348277387 = true := by
  refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel,?_⟩
  rw [show live 120821280666584203 120752767348277387 = p31_0 ++ p31_1 ++ p31_2 ++ p31_3 from by decide +kernel]
  simp only [List.all_append,checked31_0,checked31_1,checked31_2,checked31_3,Bool.and_self]
theorem donor31 {s x y z : Nat} (mark : Marked 24 s 120821280666584203 x y z) :
    LightExcluded s 24 120821280666584203 x y z := applyCheck pass31 mark
#print axioms donor31
end C24Far
