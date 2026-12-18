import BranchCheck
namespace C3Low
open C3Stem
set_option maxRecDepth 18000
set_option maxHeartbeats 600000000
def donor1 : List (Nat × Nat) := [(14079546784190842059, 225198879731107019), (14081798566824658123, 225198879731107019), (10638799968620798155, 10638799968619749579)]
theorem pass1_0 : accepted 14079546784190842059 225198879731107019 = true := by decide +kernel
theorem pass1_1 : accepted 14081798566824658123 225198879731107019 = true := by decide +kernel
theorem pass1_2 : accepted 10638799968620798155 10638799968619749579 = true := by decide +kernel
theorem checked1 : donor1.all (fun (m,d) => accepted m d) = true := by
  simp only [donor1,List.all_cons,List.all_nil,pass1_0,pass1_1,pass1_2,Bool.and_self]
#print axioms checked1
end C3Low
