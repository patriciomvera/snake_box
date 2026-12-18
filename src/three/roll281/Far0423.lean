import Fast24
namespace C24Far
open C3Rows SnakeCross3PortColor C3Sat C3Extra
set_option maxRecDepth 40000
set_option maxHeartbeats 600000000
def p423_0 : List Key := [(5306730630578479243, 0, 37, 55), (5306730630578479243, 0, 55, 37), (5306730630578479243, 20, 37, 55)]
theorem checked423_0 : p423_0.all (fun (_,x,y,z) => !possible 5306730630578479243 x y z) = true := by decide +kernel
def p423_1 : List Key := [(5306730630578479243, 20, 55, 37), (5306730630578479243, 37, 0, 20)]
theorem checked423_1 : p423_1.all (fun (_,x,y,z) => !possible 5306730630578479243 x y z) = true := by decide +kernel
def p423_2 : List Key := [(5306730630578479243, 37, 20, 0), (5306730630578479243, 55, 0, 20)]
theorem checked423_2 : p423_2.all (fun (_,x,y,z) => !possible 5306730630578479243 x y z) = true := by decide +kernel
def p423_3 : List Key := [(5306730630578479243, 55, 20, 0)]
theorem checked423_3 : p423_3.all (fun (_,x,y,z) => !possible 5306730630578479243 x y z) = true := by decide +kernel
theorem pass423 : accepted 5306730630578479243 5261694496865820811 = true := by
  refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel,?_⟩
  rw [show live 5306730630578479243 5261694496865820811 = p423_0 ++ p423_1 ++ p423_2 ++ p423_3 from by decide +kernel]
  simp only [List.all_append,checked423_0,checked423_1,checked423_2,checked423_3,Bool.and_self]
theorem donor423 {s x y z : Nat} (mark : Marked 24 s 5306730630578479243 x y z) :
    LightExcluded s 24 5306730630578479243 x y z := applyCheck pass423 mark
#print axioms donor423
end C24Far
