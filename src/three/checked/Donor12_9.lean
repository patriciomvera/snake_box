import BranchCheck
namespace C3Affine
open C3Stem
set_option maxHeartbeats 400000000
set_option maxRecDepth 18000
def donor9 : List (Nat × Nat) := [(9837896044127503499, 661701771), (14413519180675466379, 661701771), (9837861959267042443, 661701771)]
theorem pass9_0 : accepted 9837896044127503499 661701771 = true := by decide +kernel
theorem pass9_1 : accepted 14413519180675466379 661701771 = true := by decide +kernel
theorem pass9_2 : accepted 9837861959267042443 661701771 = true := by decide +kernel
theorem checked9 : donor9.all (fun (m,d) => accepted m d) = true := by
  simp only [donor9,List.all_cons,List.all_nil,pass9_0,pass9_1,pass9_2,Bool.and_self]
#print axioms checked9
end C3Affine
