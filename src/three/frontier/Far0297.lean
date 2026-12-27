import Fast24
namespace C24Far
open C3Rows SnakeCross3PortColor C3Sat C3Extra
set_option maxRecDepth 40000
set_option maxHeartbeats 600000000
def p297_0 : List Key := [(2997465871687143563, 0, 22, 55)]
theorem checked297_0 : p297_0.all (fun (_,x,y,z) => !possible 2997465871687143563 x y z) = true := by decide +kernel
def p297_1 : List Key := [(2997465871687143563, 0, 55, 22), (2997465871687143563, 22, 0, 34)]
theorem checked297_1 : p297_1.all (fun (_,x,y,z) => !possible 2997465871687143563 x y z) = true := by decide +kernel
def p297_2 : List Key := [(2997465871687143563, 22, 34, 0), (2997465871687143563, 34, 22, 55)]
theorem checked297_2 : p297_2.all (fun (_,x,y,z) => !possible 2997465871687143563 x y z) = true := by decide +kernel
def p297_3 : List Key := [(2997465871687143563, 34, 55, 22), (2997465871687143563, 55, 0, 34)]
theorem checked297_3 : p297_3.all (fun (_,x,y,z) => !possible 2997465871687143563 x y z) = true := by decide +kernel
def p297_4 : List Key := [(2997465871687143563, 55, 34, 0)]
theorem checked297_4 : p297_4.all (fun (_,x,y,z) => !possible 2997465871687143563 x y z) = true := by decide +kernel
theorem pass297 : accepted 2997465871687143563 2382724522345287819 = true := by
  refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel,?_⟩
  rw [show live 2997465871687143563 2382724522345287819 = p297_0 ++ p297_1 ++ p297_2 ++ p297_3 ++ p297_4 from by decide +kernel]
  simp only [List.all_append,checked297_0,checked297_1,checked297_2,checked297_3,checked297_4,Bool.and_self]
theorem donor297 {s x y z : Nat} (mark : Marked 24 s 2997465871687143563 x y z) :
    LightExcluded s 24 2997465871687143563 x y z := applyCheck pass297 mark
#print axioms donor297
end C24Far
