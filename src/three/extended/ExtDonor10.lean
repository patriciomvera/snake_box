import Light26
namespace Q7Extend
open C3Rows SnakeCross3PortColor C3Sat C3Extra
set_option maxRecDepth 40000
set_option maxHeartbeats 600000000
def p10_0 : List Key := [(13946323616000159883, 0, 37, 43), (13946323616000159883, 0, 43, 37), (13946323616000159883, 25, 37, 43), (13946323616000159883, 25, 43, 37)]
theorem checked10_0 : p10_0.all (fun (_,x,y,z) => !possible 13946323616000159883 x y z) = true := by decide +kernel
def p10_1 : List Key := [(13946323616000159883, 37, 0, 25), (13946323616000159883, 37, 25, 0), (13946323616000159883, 43, 0, 25), (13946323616000159883, 43, 25, 0)]
theorem checked10_1 : p10_1.all (fun (_,x,y,z) => !possible 13946323616000159883 x y z) = true := by decide +kernel
theorem pass10 : accepted 13946323616000159883 508866699 = true := by
  refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel,?_⟩
  rw [show live 13946323616000159883 508866699 = p10_0 ++ p10_1 from by decide +kernel]
  simp only [List.all_append,checked10_0,checked10_1,Bool.and_self]
theorem donor10 {s x y z : Nat} (mark : Marked 26 s 13946323616000159883 x y z) :
    LightExcluded 0 22 13946323616000159883 x y z := applyCheck pass10 mark
#print axioms donor10
end Q7Extend
