import Fast24
namespace C24Far
open C3Rows SnakeCross3PortColor C3Sat C3Extra
set_option maxRecDepth 40000
set_option maxHeartbeats 600000000
def p252_0 : List Key := [(1829352483538125963, 0, 25, 59), (1829352483538125963, 0, 59, 25)]
theorem checked252_0 : p252_0.all (fun (_,x,y,z) => !possible 1829352483538125963 x y z) = true := by decide +kernel
def p252_1 : List Key := [(1829352483538125963, 25, 0, 34), (1829352483538125963, 25, 34, 0)]
theorem checked252_1 : p252_1.all (fun (_,x,y,z) => !possible 1829352483538125963 x y z) = true := by decide +kernel
def p252_2 : List Key := [(1829352483538125963, 34, 25, 59), (1829352483538125963, 34, 59, 25)]
theorem checked252_2 : p252_2.all (fun (_,x,y,z) => !possible 1829352483538125963 x y z) = true := by decide +kernel
def p252_3 : List Key := [(1829352483538125963, 59, 0, 34), (1829352483538125963, 59, 34, 0)]
theorem checked252_3 : p252_3.all (fun (_,x,y,z) => !possible 1829352483538125963 x y z) = true := by decide +kernel
theorem pass252 : accepted 1829352483538125963 18014690638873739 = true := by
  refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel,?_⟩
  rw [show live 1829352483538125963 18014690638873739 = p252_0 ++ p252_1 ++ p252_2 ++ p252_3 from by decide +kernel]
  simp only [List.all_append,checked252_0,checked252_1,checked252_2,checked252_3,Bool.and_self]
theorem donor252 {s x y z : Nat} (mark : Marked 24 s 1829352483538125963 x y z) :
    LightExcluded s 24 1829352483538125963 x y z := applyCheck pass252 mark
#print axioms donor252
end C24Far
