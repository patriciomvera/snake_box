import BranchCheck
namespace C3Low
open C3Stem
set_option maxRecDepth 18000
set_option maxHeartbeats 600000000
def donor2 : List (Nat × Nat) := [(129247816228065419, 129197015354888331), (9323346661663363211, 99974624808587403), (7501632847057571979, 2889946828630184075)]
theorem pass2_0 : accepted 129247816228065419 129197015354888331 = true := by decide +kernel
theorem pass2_1 : accepted 9323346661663363211 99974624808587403 = true := by decide +kernel
theorem pass2_2 : accepted 7501632847057571979 2889946828630184075 = true := by decide +kernel
theorem checked2 : donor2.all (fun (m,d) => accepted m d) = true := by
  simp only [donor2,List.all_cons,List.all_nil,pass2_0,pass2_1,pass2_2,Bool.and_self]
#print axioms checked2
end C3Low
