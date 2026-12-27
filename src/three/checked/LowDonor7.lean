import BranchCheck
namespace C3Low
open C3Stem
set_option maxRecDepth 18000
set_option maxHeartbeats 600000000
def donor7 : List (Nat × Nat) := [(10476268165733339275, 1252896128878563467), (7504997352639349899, 2893311334211961995), (7576474541976765579, 2964788523549377675)]
theorem pass7_0 : accepted 10476268165733339275 1252896128878563467 = true := by decide +kernel
theorem pass7_1 : accepted 7504997352639349899 2893311334211961995 = true := by decide +kernel
theorem pass7_2 : accepted 7576474541976765579 2964788523549377675 = true := by decide +kernel
theorem checked7 : donor7.all (fun (m,d) => accepted m d) = true := by
  simp only [donor7,List.all_cons,List.all_nil,pass7_0,pass7_1,pass7_2,Bool.and_self]
#print axioms checked7
end C3Low
