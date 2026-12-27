import BranchCheck
namespace C3Affine
open C3Stem
set_option maxHeartbeats 400000000
set_option maxRecDepth 18000
def donor2 : List (Nat × Nat) := [(9339492783472275659, 4503806325846219), (9483610153375002827, 4503806325846219), (9334593634824144011, 1045480587)]
theorem checked2 : donor2.all (fun (m,d) => accepted m d) = true := by
  decide +kernel
#print axioms checked2
end C3Affine
