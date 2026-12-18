import BranchCheck
namespace C3Stem
set_option maxRecDepth 18000
set_option maxHeartbeats 600000000
def group2 : List (Nat × Nat) := [(11640403658152398987, 508874891), (11640438773805011083, 508874891), (13946279635535057035, 508874891), (11640438825344618635, 508874891)]
theorem group2_checked : group2.all (fun (m,d) => accepted m d) = true := by
  decide +kernel
#print axioms group2_checked
end C3Stem
