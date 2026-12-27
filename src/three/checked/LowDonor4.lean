import BranchCheck
namespace C3Low
open C3Stem
set_option maxRecDepth 18000
set_option maxHeartbeats 600000000
def donor4 : List (Nat × Nat) := [(14018065667380793483, 14018016790652965003), (14024498909914910859, 14024217434938200203), (14024506606496305291, 14024225131519594635)]
theorem pass4_0 : accepted 14018065667380793483 14018016790652965003 = true := by decide +kernel
theorem pass4_1 : accepted 14024498909914910859 14024217434938200203 = true := by decide +kernel
theorem pass4_2 : accepted 14024506606496305291 14024225131519594635 = true := by decide +kernel
theorem checked4 : donor4.all (fun (m,d) => accepted m d) = true := by
  simp only [donor4,List.all_cons,List.all_nil,pass4_0,pass4_1,pass4_2,Bool.and_self]
#print axioms checked4
end C3Low
