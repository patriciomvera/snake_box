import BranchCheck
namespace C3Affine
open C3Stem
set_option maxHeartbeats 400000000
set_option maxRecDepth 18000
def donor4 : List (Nat × Nat) := [(13882085628936504459, 1045480587), (13953562818273920139, 1045480587), (13882119713796965515, 1045480587)]
theorem pass4_0 : accepted 13882085628936504459 1045480587 = true := by decide +kernel
theorem pass4_1 : accepted 13953562818273920139 1045480587 = true := by decide +kernel
theorem pass4_2 : accepted 13882119713796965515 1045480587 = true := by decide +kernel
theorem checked4 : donor4.all (fun (m,d) => accepted m d) = true := by
  simp only [donor4,List.all_cons,List.all_nil,pass4_0,pass4_1,pass4_2,Bool.and_self]
#print axioms checked4
end C3Affine
