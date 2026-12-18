import BranchCheck
namespace C3Stem
set_option maxRecDepth 18000
set_option maxHeartbeats 600000000
def group1 : List (Nat × Nat) := [(11568391006652256395, 508874891), (11568383310070861963, 508874891), (11640438705085534347, 508874891), (13946246667366092939, 508874891)]
theorem group1_checked : group1.all (fun (m,d) => accepted m d) = true := by
  decide +kernel
#print axioms group1_checked
end C3Stem
