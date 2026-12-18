import BranchCheck
namespace C3Low
open C3Stem
set_option maxRecDepth 18000
set_option maxHeartbeats 600000000
def donor5 : List (Nat × Nat) := [(7569184779348005003, 2957498760920617099), (15177428111102103691, 15177146636125393035), (15177420414520709259, 15177138939543998603)]
theorem pass5_0 : accepted 7569184779348005003 2957498760920617099 = true := by decide +kernel
theorem pass5_1 : accepted 15177428111102103691 15177146636125393035 = true := by decide +kernel
theorem pass5_2 : accepted 15177420414520709259 15177138939543998603 = true := by decide +kernel
theorem checked5 : donor5.all (fun (m,d) => accepted m d) = true := by
  simp only [donor5,List.all_cons,List.all_nil,pass5_0,pass5_1,pass5_2,Bool.and_self]
#print axioms checked5
end C3Low
