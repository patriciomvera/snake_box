import Fast24
namespace C24Far
open C3Rows SnakeCross3PortColor C3Sat C3Extra
set_option maxRecDepth 40000
set_option maxHeartbeats 600000000
def p378_0 : List Key := [(5263417570017706123, 0, 34, 62), (5263417570017706123, 0, 62, 34), (5263417570017706123, 34, 0, 37)]
theorem checked378_0 : p378_0.all (fun (_,x,y,z) => !possible 5263417570017706123 x y z) = true := by decide +kernel
def p378_1 : List Key := [(5263417570017706123, 34, 37, 0), (5263417570017706123, 37, 34, 62), (5263417570017706123, 37, 62, 34), (5263417570017706123, 62, 0, 37)]
theorem checked378_1 : p378_1.all (fun (_,x,y,z) => !possible 5263417570017706123 x y z) = true := by decide +kernel
def p378_2 : List Key := [(5263417570017706123, 62, 37, 0)]
theorem checked378_2 : p378_2.all (fun (_,x,y,z) => !possible 5263417570017706123 x y z) = true := by decide +kernel
theorem pass378 : accepted 5263417570017706123 651660890788364427 = true := by
  refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel,?_⟩
  rw [show live 5263417570017706123 651660890788364427 = p378_0 ++ p378_1 ++ p378_2 from by decide +kernel]
  simp only [List.all_append,checked378_0,checked378_1,checked378_2,Bool.and_self]
theorem donor378 {s x y z : Nat} (mark : Marked 24 s 5263417570017706123 x y z) :
    LightExcluded s 24 5263417570017706123 x y z := applyCheck pass378 mark
#print axioms donor378
end C24Far
