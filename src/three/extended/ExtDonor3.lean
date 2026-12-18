import Light26
namespace Q7Extend
open C3Rows SnakeCross3PortColor C3Sat C3Extra
set_option maxRecDepth 40000
set_option maxHeartbeats 600000000
def p3_0 : List Key := [(11640447621437640843, 0, 38, 43), (11640447621437640843, 0, 43, 38), (11640447621437640843, 25, 38, 43), (11640447621437640843, 25, 43, 38)]
theorem checked3_0 : p3_0.all (fun (_,x,y,z) => !possible 11640447621437640843 x y z) = true := by decide +kernel
def p3_1 : List Key := [(11640447621437640843, 38, 0, 25), (11640447621437640843, 38, 25, 0), (11640447621437640843, 43, 0, 25), (11640447621437640843, 43, 25, 0)]
theorem checked3_1 : p3_1.all (fun (_,x,y,z) => !possible 11640447621437640843 x y z) = true := by decide +kernel
theorem pass3 : accepted 11640447621437640843 508874891 = true := by
  refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel,?_⟩
  rw [show live 11640447621437640843 508874891 = p3_0 ++ p3_1 from by decide +kernel]
  simp only [List.all_append,checked3_0,checked3_1,Bool.and_self]
theorem donor3 {s x y z : Nat} (mark : Marked 26 s 11640447621437640843 x y z) :
    LightExcluded 0 22 11640447621437640843 x y z := applyCheck pass3 mark
#print axioms donor3
end Q7Extend
