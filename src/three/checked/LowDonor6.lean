import BranchCheck
namespace C3Low
open C3Stem
set_option maxRecDepth 18000
set_option maxHeartbeats 600000000
def donor6 : List (Nat × Nat) := [(15170979475405197451, 15170938295258763403), (15170987171986591883, 15170938295258763403), (1282169320298041483, 1282118519424864395)]
theorem pass6_0 : accepted 15170979475405197451 15170938295258763403 = true := by decide +kernel
theorem pass6_1 : accepted 15170987171986591883 15170938295258763403 = true := by decide +kernel
theorem pass6_2 : accepted 1282169320298041483 1282118519424864395 = true := by decide +kernel
theorem checked6 : donor6.all (fun (m,d) => accepted m d) = true := by
  simp only [donor6,List.all_cons,List.all_nil,pass6_0,pass6_1,pass6_2,Bool.and_self]
#print axioms checked6
end C3Low
