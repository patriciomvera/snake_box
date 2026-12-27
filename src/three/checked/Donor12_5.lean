import BranchCheck
namespace C3Affine
open C3Stem
set_option maxHeartbeats 400000000
set_option maxRecDepth 18000
def donor5 : List (Nat × Nat) := [(9270408406602138763, 1045480587), (9341885595939554443, 1045480587), (9270442491462599819, 1045480587)]
theorem pass5_0 : accepted 9270408406602138763 1045480587 = true := by decide +kernel
theorem pass5_1 : accepted 9341885595939554443 1045480587 = true := by decide +kernel
theorem pass5_2 : accepted 9270442491462599819 1045480587 = true := by decide +kernel
theorem checked5 : donor5.all (fun (m,d) => accepted m d) = true := by
  simp only [donor5,List.all_cons,List.all_nil,pass5_0,pass5_1,pass5_2,Bool.and_self]
#print axioms checked5
end C3Affine
