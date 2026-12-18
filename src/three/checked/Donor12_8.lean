import BranchCheck
namespace C3Affine
open C3Stem
set_option maxHeartbeats 400000000
set_option maxRecDepth 18000
def donor8 : List (Nat × Nat) := [(14413535810788836491, 661701771), (9837878589380412555, 661701771), (14413553265535927435, 661701771)]
theorem pass8_0 : accepted 14413535810788836491 661701771 = true := by decide +kernel
theorem pass8_1 : accepted 9837878589380412555 661701771 = true := by decide +kernel
theorem pass8_2 : accepted 14413553265535927435 661701771 = true := by decide +kernel
theorem checked8 : donor8.all (fun (m,d) => accepted m d) = true := by
  simp only [donor8,List.all_cons,List.all_nil,pass8_0,pass8_1,pass8_2,Bool.and_self]
#print axioms checked8
end C3Affine
