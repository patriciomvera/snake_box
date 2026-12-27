import Light26
namespace Q7Extend
open C3Rows SnakeCross3PortColor C3Sat C3Extra
set_option maxRecDepth 40000
set_option maxHeartbeats 600000000
def p2_0 : List Key := [(11640446539105882251, 0, 43, 56), (11640446539105882251, 0, 56, 43), (11640446539105882251, 25, 43, 56)]
theorem checked2_0 : p2_0.all (fun (_,x,y,z) => !possible 11640446539105882251 x y z) = true := by decide +kernel
def p2_1 : List Key := [(11640446539105882251, 25, 56, 43), (11640446539105882251, 43, 0, 25), (11640446539105882251, 43, 25, 0)]
theorem checked2_1 : p2_1.all (fun (_,x,y,z) => !possible 11640446539105882251 x y z) = true := by decide +kernel
def p2_2 : List Key := [(11640446539105882251, 56, 0, 25), (11640446539105882251, 56, 25, 0)]
theorem checked2_2 : p2_2.all (fun (_,x,y,z) => !possible 11640446539105882251 x y z) = true := by decide +kernel
theorem pass2 : accepted 11640446539105882251 508874891 = true := by
  refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel,?_⟩
  rw [show live 11640446539105882251 508874891 = p2_0 ++ p2_1 ++ p2_2 from by decide +kernel]
  simp only [List.all_append,checked2_0,checked2_1,checked2_2,Bool.and_self]
theorem donor2 {s x y z : Nat} (mark : Marked 26 s 11640446539105882251 x y z) :
    LightExcluded 0 22 11640446539105882251 x y z := applyCheck pass2 mark
#print axioms donor2
end Q7Extend
