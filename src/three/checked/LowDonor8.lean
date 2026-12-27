import BranchCheck
namespace C3Low
open C3Stem
set_option maxRecDepth 18000
set_option maxHeartbeats 600000000
def donor8 : List (Nat × Nat) := [(14422560464789619851, 14422560464785425547), (14422560465024500875, 14422560465020306571), (11640410255324923019, 11640409757108716683)]
theorem pass8_0 : accepted 14422560464789619851 14422560464785425547 = true := by decide +kernel
theorem pass8_1 : accepted 14422560465024500875 14422560465020306571 = true := by decide +kernel
theorem pass8_2 : accepted 11640410255324923019 11640409757108716683 = true := by decide +kernel
theorem checked8 : donor8.all (fun (m,d) => accepted m d) = true := by
  simp only [donor8,List.all_cons,List.all_nil,pass8_0,pass8_1,pass8_2,Bool.and_self]
#print axioms checked8
end C3Low
