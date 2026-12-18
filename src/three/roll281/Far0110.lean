import Fast24
namespace C24Far
open C3Rows SnakeCross3PortColor C3Sat C3Extra
set_option maxRecDepth 40000
set_option maxHeartbeats 600000000
def p110_0 : List Key := [(268305321515324555, 0, 22, 38), (268305321515324555, 0, 38, 22), (268305321515324555, 22, 0, 51)]
theorem checked110_0 : p110_0.all (fun (_,x,y,z) => !possible 268305321515324555 x y z) = true := by decide +kernel
def p110_1 : List Key := [(268305321515324555, 22, 51, 0), (268305321515324555, 38, 0, 51), (268305321515324555, 38, 51, 0)]
theorem checked110_1 : p110_1.all (fun (_,x,y,z) => !possible 268305321515324555 x y z) = true := by decide +kernel
def p110_2 : List Key := [(268305321515324555, 51, 22, 38)]
theorem checked110_2 : p110_2.all (fun (_,x,y,z) => !possible 268305321515324555 x y z) = true := by decide +kernel
def p110_3 : List Key := [(268305321515324555, 51, 38, 22)]
theorem checked110_3 : p110_3.all (fun (_,x,y,z) => !possible 268305321515324555 x y z) = true := by decide +kernel
theorem pass110 : accepted 268305321515324555 268300631339470987 = true := by
  refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel,?_⟩
  rw [show live 268305321515324555 268300631339470987 = p110_0 ++ p110_1 ++ p110_2 ++ p110_3 from by decide +kernel]
  simp only [List.all_append,checked110_0,checked110_1,checked110_2,checked110_3,Bool.and_self]
theorem donor110 {s x y z : Nat} (mark : Marked 24 s 268305321515324555 x y z) :
    LightExcluded s 24 268305321515324555 x y z := applyCheck pass110 mark
#print axioms donor110
end C24Far
