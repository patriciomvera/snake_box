import Light26
namespace Q7Extend
open C3Rows SnakeCross3PortColor C3Sat C3Extra
set_option maxRecDepth 40000
set_option maxHeartbeats 600000000
def p6_0 : List Key := [(13878737616029143179, 0, 45, 62), (13878737616029143179, 0, 62, 45), (13878737616029143179, 22, 45, 62)]
theorem checked6_0 : p6_0.all (fun (_,x,y,z) => !possible 13878737616029143179 x y z) = true := by decide +kernel
def p6_1 : List Key := [(13878737616029143179, 22, 62, 45), (13878737616029143179, 45, 0, 22), (13878737616029143179, 45, 22, 0)]
theorem checked6_1 : p6_1.all (fun (_,x,y,z) => !possible 13878737616029143179 x y z) = true := by decide +kernel
def p6_2 : List Key := [(13878737616029143179, 62, 0, 22), (13878737616029143179, 62, 22, 0)]
theorem checked6_2 : p6_2.all (fun (_,x,y,z) => !possible 13878737616029143179 x y z) = true := by decide +kernel
theorem pass6 : accepted 13878737616029143179 1044697227 = true := by
  refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel,?_⟩
  rw [show live 13878737616029143179 1044697227 = p6_0 ++ p6_1 ++ p6_2 from by decide +kernel]
  simp only [List.all_append,checked6_0,checked6_1,checked6_2,Bool.and_self]
theorem donor6 {s x y z : Nat} (mark : Marked 26 s 13878737616029143179 x y z) :
    LightExcluded 0 22 13878737616029143179 x y z := applyCheck pass6 mark
#print axioms donor6
end Q7Extend
