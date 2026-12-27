import Fast24
namespace C24Far
open C3Rows SnakeCross3PortColor C3Sat C3Extra
set_option maxRecDepth 40000
set_option maxHeartbeats 600000000
def p278_0 : List Key := [(2565975574494597323, 0, 31, 55), (2565975574494597323, 0, 55, 31)]
theorem checked278_0 : p278_0.all (fun (_,x,y,z) => !possible 2565975574494597323 x y z) = true := by decide +kernel
def p278_1 : List Key := [(2565975574494597323, 31, 0, 43), (2565975574494597323, 31, 43, 0), (2565975574494597323, 43, 31, 55)]
theorem checked278_1 : p278_1.all (fun (_,x,y,z) => !possible 2565975574494597323 x y z) = true := by decide +kernel
def p278_2 : List Key := [(2565975574494597323, 43, 55, 31), (2565975574494597323, 55, 0, 43), (2565975574494597323, 55, 43, 0)]
theorem checked278_2 : p278_2.all (fun (_,x,y,z) => !possible 2565975574494597323 x y z) = true := by decide +kernel
theorem pass278 : accepted 2565975574494597323 2526569075406033099 = true := by
  refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel,?_⟩
  rw [show live 2565975574494597323 2526569075406033099 = p278_0 ++ p278_1 ++ p278_2 from by decide +kernel]
  simp only [List.all_append,checked278_0,checked278_1,checked278_2,Bool.and_self]
theorem donor278 {s x y z : Nat} (mark : Marked 24 s 2565975574494597323 x y z) :
    LightExcluded s 24 2565975574494597323 x y z := applyCheck pass278 mark
#print axioms donor278
end C24Far
