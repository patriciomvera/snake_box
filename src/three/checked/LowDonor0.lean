import BranchCheck
namespace C3Low
open C3Stem
set_option maxRecDepth 18000
set_option maxHeartbeats 600000000
def donor0 : List (Nat × Nat) := [(4836493474666926283, 224807456239538379), (4836493474131103947, 224807455703716043), (4871959319082717387, 260273300655329483)]
theorem pass0_0 : accepted 4836493474666926283 224807456239538379 = true := by decide +kernel
theorem pass0_1 : accepted 4836493474131103947 224807455703716043 = true := by decide +kernel
theorem pass0_2 : accepted 4871959319082717387 260273300655329483 = true := by decide +kernel
theorem checked0 : donor0.all (fun (m,d) => accepted m d) = true := by
  simp only [donor0,List.all_cons,List.all_nil,pass0_0,pass0_1,pass0_2,Bool.and_self]
#print axioms checked0
end C3Low
