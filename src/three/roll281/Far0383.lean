import Fast24
namespace C24Far
open C3Rows SnakeCross3PortColor C3Sat C3Extra
set_option maxRecDepth 40000
set_option maxHeartbeats 600000000
def p383_0 : List Key := [(5270138882834604171, 0, 34, 62), (5270138882834604171, 0, 62, 34)]
theorem checked383_0 : p383_0.all (fun (_,x,y,z) => !possible 5270138882834604171 x y z) = true := by decide +kernel
def p383_1 : List Key := [(5270138882834604171, 34, 0, 37), (5270138882834604171, 34, 37, 0), (5270138882834604171, 37, 34, 62)]
theorem checked383_1 : p383_1.all (fun (_,x,y,z) => !possible 5270138882834604171 x y z) = true := by decide +kernel
def p383_2 : List Key := [(5270138882834604171, 37, 62, 34), (5270138882834604171, 62, 0, 37), (5270138882834604171, 62, 37, 0)]
theorem checked383_2 : p383_2.all (fun (_,x,y,z) => !possible 5270138882834604171 x y z) = true := by decide +kernel
theorem pass383 : accepted 5270138882834604171 658382203605262475 = true := by
  refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel,?_⟩
  rw [show live 5270138882834604171 658382203605262475 = p383_0 ++ p383_1 ++ p383_2 from by decide +kernel]
  simp only [List.all_append,checked383_0,checked383_1,checked383_2,Bool.and_self]
theorem donor383 {s x y z : Nat} (mark : Marked 24 s 5270138882834604171 x y z) :
    LightExcluded s 24 5270138882834604171 x y z := applyCheck pass383 mark
#print axioms donor383
end C24Far
