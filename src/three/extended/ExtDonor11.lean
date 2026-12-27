import Light26
namespace Q7Extend
open C3Rows SnakeCross3PortColor C3Sat C3Extra
set_option maxRecDepth 40000
set_option maxHeartbeats 600000000
def p11_0 : List Key := [(13953571614366942347, 0, 43, 62), (13953571614366942347, 0, 62, 43), (13953571614366942347, 22, 43, 62)]
theorem checked11_0 : p11_0.all (fun (_,x,y,z) => !possible 13953571614366942347 x y z) = true := by decide +kernel
def p11_1 : List Key := [(13953571614366942347, 22, 62, 43), (13953571614366942347, 43, 0, 22), (13953571614366942347, 43, 22, 0)]
theorem checked11_1 : p11_1.all (fun (_,x,y,z) => !possible 13953571614366942347 x y z) = true := by decide +kernel
def p11_2 : List Key := [(13953571614366942347, 62, 0, 22), (13953571614366942347, 62, 22, 0)]
theorem checked11_2 : p11_2.all (fun (_,x,y,z) => !possible 13953571614366942347 x y z) = true := by decide +kernel
theorem pass11 : accepted 13953571614366942347 1045480587 = true := by
  refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel,?_⟩
  rw [show live 13953571614366942347 1045480587 = p11_0 ++ p11_1 ++ p11_2 from by decide +kernel]
  simp only [List.all_append,checked11_0,checked11_1,checked11_2,Bool.and_self]
theorem donor11 {s x y z : Nat} (mark : Marked 26 s 13953571614366942347 x y z) :
    LightExcluded 0 22 13953571614366942347 x y z := applyCheck pass11 mark
#print axioms donor11
end Q7Extend
