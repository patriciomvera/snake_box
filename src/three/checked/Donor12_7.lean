import BranchCheck
namespace C3Affine
open C3Stem
set_option maxHeartbeats 400000000
set_option maxRecDepth 18000
def donor7 : List (Nat × Nat) := [(15566439585770685579, 661701771), (15027432734994777227, 661701771), (15565894365442262155, 661701771)]
theorem pass7_0 : accepted 15566439585770685579 661701771 = true := by decide +kernel
theorem pass7_1 : accepted 15027432734994777227 661701771 = true := by decide +kernel
theorem pass7_2 : accepted 15565894365442262155 661701771 = true := by decide +kernel
theorem checked7 : donor7.all (fun (m,d) => accepted m d) = true := by
  simp only [donor7,List.all_cons,List.all_nil,pass7_0,pass7_1,pass7_2,Bool.and_self]
#print axioms checked7
end C3Affine
