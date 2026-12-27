import BranchCheck
namespace C3Stem
set_option maxRecDepth 18000
set_option maxHeartbeats 600000000
def group4 : List (Nat × Nat) := [(9334595833310793867, 508874891), (11639875892571066507, 508874891), (16213844264119226507, 508874891), (11638187042710802571, 508874891)]
theorem group4_checked : group4.all (fun (m,d) => accepted m d) = true := by
  decide +kernel
#print axioms group4_checked
end C3Stem
