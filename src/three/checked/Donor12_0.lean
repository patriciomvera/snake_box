import BranchCheck
namespace C3Affine
open C3Stem
set_option maxHeartbeats 400000000
set_option maxRecDepth 18000
def donor0 : List (Nat × Nat) := [(9483046120972382411, 4503806325846219), (14059829242287386827, 4503806325846219), (14095156550887829707, 4503806325846219)]
theorem pass0_0 : accepted 9483046120972382411 4503806325846219 = true := by decide +kernel
theorem pass0_1 : accepted 14059829242287386827 4503806325846219 = true := by decide +kernel
theorem pass0_2 : accepted 14095156550887829707 4503806325846219 = true := by decide +kernel
theorem checked0 : donor0.all (fun (m,d) => accepted m d) = true := by
  simp only [donor0,List.all_cons,List.all_nil,pass0_0,pass0_1,pass0_2,Bool.and_self]
#print axioms checked0
end C3Affine
