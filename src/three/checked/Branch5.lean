import BranchCheck
namespace C3Stem
set_option maxRecDepth 18000
set_option maxHeartbeats 600000000
def group5 : List (Nat × Nat) := [(11640157367547777163, 508874891), (11604410045505523851, 508874891), (2417066805669712011, 508874891)]
theorem group5_checked : group5.all (fun (m,d) => accepted m d) = true := by
  decide +kernel
#print axioms group5_checked
end C3Stem
