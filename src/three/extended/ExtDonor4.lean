import Light26
namespace Q7Extend
open C3Rows SnakeCross3PortColor C3Sat C3Extra
set_option maxRecDepth 40000
set_option maxHeartbeats 600000000
def p4_0 : List Key := [(11640448600690184331, 0, 36, 56), (11640448600690184331, 0, 56, 36)]
theorem checked4_0 : p4_0.all (fun (_,x,y,z) => !possible 11640448600690184331 x y z) = true := by decide +kernel
def p4_1 : List Key := [(11640448600690184331, 25, 36, 56), (11640448600690184331, 25, 56, 36)]
theorem checked4_1 : p4_1.all (fun (_,x,y,z) => !possible 11640448600690184331 x y z) = true := by decide +kernel
def p4_2 : List Key := [(11640448600690184331, 36, 0, 25), (11640448600690184331, 36, 25, 0), (11640448600690184331, 56, 0, 25)]
theorem checked4_2 : p4_2.all (fun (_,x,y,z) => !possible 11640448600690184331 x y z) = true := by decide +kernel
def p4_3 : List Key := [(11640448600690184331, 56, 25, 0)]
theorem checked4_3 : p4_3.all (fun (_,x,y,z) => !possible 11640448600690184331 x y z) = true := by decide +kernel
theorem pass4 : accepted 11640448600690184331 508874891 = true := by
  refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel,?_⟩
  rw [show live 11640448600690184331 508874891 = p4_0 ++ p4_1 ++ p4_2 ++ p4_3 from by decide +kernel]
  simp only [List.all_append,checked4_0,checked4_1,checked4_2,checked4_3,Bool.and_self]
theorem donor4 {s x y z : Nat} (mark : Marked 26 s 11640448600690184331 x y z) :
    LightExcluded 0 22 11640448600690184331 x y z := applyCheck pass4 mark
#print axioms donor4
end Q7Extend
