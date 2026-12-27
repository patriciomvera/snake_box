import BranchCheck
namespace C3Low
open C3Stem
set_option maxRecDepth 18000
set_option maxHeartbeats 600000000
def donor3 : List (Nat × Nat) := [(7569184779883827339, 2957498761456439435), (14089552614883905675, 216213962769092747), (14018057970799399051, 14018016790652965003)]
theorem pass3_0 : accepted 7569184779883827339 2957498761456439435 = true := by decide +kernel
theorem pass3_1 : accepted 14089552614883905675 216213962769092747 = true := by decide +kernel
theorem pass3_2 : accepted 14018057970799399051 14018016790652965003 = true := by decide +kernel
theorem checked3 : donor3.all (fun (m,d) => accepted m d) = true := by
  simp only [donor3,List.all_cons,List.all_nil,pass3_0,pass3_1,pass3_2,Bool.and_self]
#print axioms checked3
end C3Low
