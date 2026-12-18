import BranchCheck
namespace C3Affine
open C3Stem
set_option maxHeartbeats 400000000
set_option maxRecDepth 18000
def donor6 : List (Nat × Nat) := [(13946561128228242571, 1045480587), (15027425038413382795, 661701771), (15567856993697842315, 661701771)]
theorem pass6_0 : accepted 13946561128228242571 1045480587 = true := by decide +kernel
theorem pass6_1 : accepted 15027425038413382795 661701771 = true := by decide +kernel
theorem pass6_2 : accepted 15567856993697842315 661701771 = true := by decide +kernel
theorem checked6 : donor6.all (fun (m,d) => accepted m d) = true := by
  simp only [donor6,List.all_cons,List.all_nil,pass6_0,pass6_1,pass6_2,Bool.and_self]
#print axioms checked6
end C3Affine
