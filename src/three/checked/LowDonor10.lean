import BranchCheck
namespace C3Low
open C3Stem
set_option maxRecDepth 18000
set_option maxHeartbeats 600000000
def donor10 : List (Nat × Nat) := [(9841873047476281483, 9841872910037328011), (14498295993874031755, 14498295993874030731), (5277175757906420875, 5277175757906419851)]
theorem pass10_0 : accepted 9841873047476281483 9841872910037328011 = true := by decide +kernel
theorem pass10_1 : accepted 14498295993874031755 14498295993874030731 = true := by decide +kernel
theorem pass10_2 : accepted 5277175757906420875 5277175757906419851 = true := by decide +kernel
theorem checked10 : donor10.all (fun (m,d) => accepted m d) = true := by
  simp only [donor10,List.all_cons,List.all_nil,pass10_0,pass10_1,pass10_2,Bool.and_self]
#print axioms checked10
end C3Low
