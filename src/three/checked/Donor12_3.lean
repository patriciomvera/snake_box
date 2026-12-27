import BranchCheck
namespace C3Affine
open C3Stem
set_option maxHeartbeats 400000000
set_option maxRecDepth 18000
def donor3 : List (Nat × Nat) := [(13946279636071662731, 1045480587), (13946842586025084043, 1045480587), (13953597933926532235, 1045480587)]
theorem checked3 : donor3.all (fun (m,d) => accepted m d) = true := by
  decide +kernel
#print axioms checked3
end C3Affine
