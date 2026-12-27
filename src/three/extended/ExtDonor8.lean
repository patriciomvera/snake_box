import Light26
namespace Q7Extend
open C3Rows SnakeCross3PortColor C3Sat C3Extra
set_option maxRecDepth 40000
set_option maxHeartbeats 600000000
def p8_0 : List Key := [(13946279653250748555, 0, 34, 62), (13946279653250748555, 0, 62, 34)]
theorem checked8_0 : p8_0.all (fun (_,x,y,z) => !possible 13946279653250748555 x y z) = true := by decide +kernel
def p8_1 : List Key := [(13946279653250748555, 22, 34, 62)]
theorem checked8_1 : p8_1.all (fun (_,x,y,z) => !possible 13946279653250748555 x y z) = true := by decide +kernel
def p8_2 : List Key := [(13946279653250748555, 22, 62, 34)]
theorem checked8_2 : p8_2.all (fun (_,x,y,z) => !possible 13946279653250748555 x y z) = true := by decide +kernel
def p8_3 : List Key := [(13946279653250748555, 34, 0, 22)]
theorem checked8_3 : p8_3.all (fun (_,x,y,z) => !possible 13946279653250748555 x y z) = true := by decide +kernel
def p8_4 : List Key := [(13946279653250748555, 34, 22, 0), (13946279653250748555, 62, 0, 22)]
theorem checked8_4 : p8_4.all (fun (_,x,y,z) => !possible 13946279653250748555 x y z) = true := by decide +kernel
def p8_5 : List Key := [(13946279653250748555, 62, 22, 0)]
theorem checked8_5 : p8_5.all (fun (_,x,y,z) => !possible 13946279653250748555 x y z) = true := by decide +kernel
theorem pass8 : accepted 13946279653250748555 1044697227 = true := by
  refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel,?_⟩
  rw [show live 13946279653250748555 1044697227 = p8_0 ++ p8_1 ++ p8_2 ++ p8_3 ++ p8_4 ++ p8_5 from by decide +kernel]
  simp only [List.all_append,checked8_0,checked8_1,checked8_2,checked8_3,checked8_4,checked8_5,Bool.and_self]
theorem donor8 {s x y z : Nat} (mark : Marked 26 s 13946279653250748555 x y z) :
    LightExcluded 0 22 13946279653250748555 x y z := applyCheck pass8 mark
#print axioms donor8
end Q7Extend
