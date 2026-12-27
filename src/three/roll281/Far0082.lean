import Fast24
namespace C24Far
open C3Rows SnakeCross3PortColor C3Sat C3Extra
set_option maxRecDepth 40000
set_option maxHeartbeats 600000000
def p82_0 : List Key := [(260098497885270219, 0, 20, 37), (260098497885270219, 0, 37, 20)]
theorem checked82_0 : p82_0.all (fun (_,x,y,z) => !possible 260098497885270219 x y z) = true := by decide +kernel
def p82_1 : List Key := [(260098497885270219, 20, 0, 55), (260098497885270219, 20, 55, 0)]
theorem checked82_1 : p82_1.all (fun (_,x,y,z) => !possible 260098497885270219 x y z) = true := by decide +kernel
def p82_2 : List Key := [(260098497885270219, 37, 0, 55), (260098497885270219, 37, 55, 0)]
theorem checked82_2 : p82_2.all (fun (_,x,y,z) => !possible 260098497885270219 x y z) = true := by decide +kernel
def p82_3 : List Key := [(260098497885270219, 55, 20, 37), (260098497885270219, 55, 37, 20)]
theorem checked82_3 : p82_3.all (fun (_,x,y,z) => !possible 260098497885270219 x y z) = true := by decide +kernel
theorem pass82 : accepted 260098497885270219 255594692098420939 = true := by
  refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel,?_⟩
  rw [show live 260098497885270219 255594692098420939 = p82_0 ++ p82_1 ++ p82_2 ++ p82_3 from by decide +kernel]
  simp only [List.all_append,checked82_0,checked82_1,checked82_2,checked82_3,Bool.and_self]
theorem donor82 {s x y z : Nat} (mark : Marked 24 s 260098497885270219 x y z) :
    LightExcluded s 24 260098497885270219 x y z := applyCheck pass82 mark
#print axioms donor82
end C24Far
