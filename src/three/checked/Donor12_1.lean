import BranchCheck
namespace C3Affine
open C3Stem
set_option maxHeartbeats 400000000
set_option maxRecDepth 18000
def donor1 : List (Nat × Nat) := [(14059830324602630347, 4503806325846219), (9483046121106337995, 4503806325846219), (9483606872036503755, 4503806325846219)]
theorem checked1 : donor1.all (fun (m,d) => accepted m d) = true := by
  decide +kernel
#print axioms checked1
end C3Affine
