import BranchCheck
namespace C3Stem
set_option maxRecDepth 18000
set_option maxHeartbeats 600000000
def group3 : List (Nat × Nat) := [(11640448531970707595, 508874891), (11568381248486559883, 508874891), (11640437743012860043, 508874891), (11568388945067954315, 508874891)]
theorem group3_checked : group3.all (fun (m,d) => accepted m d) = true := by
  decide +kernel
#print axioms group3_checked
end C3Stem
