import BranchCheck
namespace C3Low
open C3Stem
set_option maxRecDepth 18000
set_option maxHeartbeats 600000000
def donor9 : List (Nat × Nat) := [(11640410255591261323, 11640409757375054987), (15177428111102095499, 15177146636125384843), (15177420414520701067, 15177138939543990411)]
theorem pass9_0 : accepted 11640410255591261323 11640409757375054987 = true := by decide +kernel
theorem pass9_1 : accepted 15177428111102095499 15177146636125384843 = true := by decide +kernel
theorem pass9_2 : accepted 15177420414520701067 15177138939543990411 = true := by decide +kernel
theorem checked9 : donor9.all (fun (m,d) => accepted m d) = true := by
  simp only [donor9,List.all_cons,List.all_nil,pass9_0,pass9_1,pass9_2,Bool.and_self]
#print axioms checked9
end C3Low
