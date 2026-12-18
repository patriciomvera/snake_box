import Fast24
namespace C24Far
open C3Rows SnakeCross3PortColor C3Sat C3Extra
set_option maxRecDepth 40000
set_option maxHeartbeats 600000000
def p310_0 : List Key := [(3534881988164223115, 0, 21, 49)]
theorem checked310_0 : p310_0.all (fun (_,x,y,z) => !possible 3534881988164223115 x y z) = true := by decide +kernel
def p310_1 : List Key := [(3534881988164223115, 0, 49, 21), (3534881988164223115, 21, 0, 43), (3534881988164223115, 21, 43, 0)]
theorem checked310_1 : p310_1.all (fun (_,x,y,z) => !possible 3534881988164223115 x y z) = true := by decide +kernel
def p310_2 : List Key := [(3534881988164223115, 43, 21, 49), (3534881988164223115, 43, 49, 21)]
theorem checked310_2 : p310_2.all (fun (_,x,y,z) => !possible 3534881988164223115 x y z) = true := by decide +kernel
def p310_3 : List Key := [(3534881988164223115, 49, 0, 43), (3534881988164223115, 49, 43, 0)]
theorem checked310_3 : p310_3.all (fun (_,x,y,z) => !possible 3534881988164223115 x y z) = true := by decide +kernel
theorem pass310 : accepted 3534881988164223115 3530941338482671755 = true := by
  refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel,?_⟩
  rw [show live 3534881988164223115 3530941338482671755 = p310_0 ++ p310_1 ++ p310_2 ++ p310_3 from by decide +kernel]
  simp only [List.all_append,checked310_0,checked310_1,checked310_2,checked310_3,Bool.and_self]
theorem donor310 {s x y z : Nat} (mark : Marked 24 s 3534881988164223115 x y z) :
    LightExcluded s 24 3534881988164223115 x y z := applyCheck pass310 mark
#print axioms donor310
end C24Far
