import BranchCheck
namespace C3Stem
set_option maxRecDepth 18000
set_option maxHeartbeats 600000000
def group0 : List (Nat × Nat) := [(9334593634287538315, 508874891), (11640434444477976715, 508874891), (11640438567646580875, 508874891), (11640447346559733899, 508874891)]
theorem group0_checked : group0.all (fun (m,d) => accepted m d) = true := by
  decide +kernel
#print axioms group0_checked
end C3Stem
