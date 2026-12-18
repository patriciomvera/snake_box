import Fast24
namespace C24Far
open C3Rows SnakeCross3PortColor C3Sat C3Extra
set_option maxRecDepth 40000
set_option maxHeartbeats 600000000
def p253_0 : List Key := [(1829369938018878603, 0, 25, 59), (1829369938018878603, 0, 59, 25)]
theorem checked253_0 : p253_0.all (fun (_,x,y,z) => !possible 1829369938018878603 x y z) = true := by decide +kernel
def p253_1 : List Key := [(1829369938018878603, 25, 0, 34), (1829369938018878603, 25, 34, 0)]
theorem checked253_1 : p253_1.all (fun (_,x,y,z) => !possible 1829369938018878603 x y z) = true := by decide +kernel
def p253_2 : List Key := [(1829369938018878603, 34, 25, 59), (1829369938018878603, 34, 59, 25)]
theorem checked253_2 : p253_2.all (fun (_,x,y,z) => !possible 1829369938018878603 x y z) = true := by decide +kernel
def p253_3 : List Key := [(1829369938018878603, 59, 0, 34), (1829369938018878603, 59, 34, 0)]
theorem checked253_3 : p253_3.all (fun (_,x,y,z) => !possible 1829369938018878603 x y z) = true := by decide +kernel
theorem pass253 : accepted 1829369938018878603 18014690638873739 = true := by
  refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel,?_⟩
  rw [show live 1829369938018878603 18014690638873739 = p253_0 ++ p253_1 ++ p253_2 ++ p253_3 from by decide +kernel]
  simp only [List.all_append,checked253_0,checked253_1,checked253_2,checked253_3,Bool.and_self]
theorem donor253 {s x y z : Nat} (mark : Marked 24 s 1829369938018878603 x y z) :
    LightExcluded s 24 1829369938018878603 x y z := applyCheck pass253 mark
#print axioms donor253
end C24Far
