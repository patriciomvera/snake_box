import Fast24
namespace C24Far
open C3Rows SnakeCross3PortColor C3Sat C3Extra
set_option maxRecDepth 40000
set_option maxHeartbeats 600000000
def p151_0 : List Key := [(651661249701266571, 0, 34, 56), (651661249701266571, 0, 56, 34), (651661249701266571, 25, 34, 56)]
theorem checked151_0 : p151_0.all (fun (_,x,y,z) => !possible 651661249701266571 x y z) = true := by decide +kernel
def p151_1 : List Key := [(651661249701266571, 25, 56, 34), (651661249701266571, 34, 0, 25), (651661249701266571, 34, 25, 0), (651661249701266571, 56, 0, 25)]
theorem checked151_1 : p151_1.all (fun (_,x,y,z) => !possible 651661249701266571 x y z) = true := by decide +kernel
def p151_2 : List Key := [(651661249701266571, 56, 25, 0)]
theorem checked151_2 : p151_2.all (fun (_,x,y,z) => !possible 651661249701266571 x y z) = true := by decide +kernel
theorem pass151 : accepted 651661249701266571 911525003 = true := by
  refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel,?_⟩
  rw [show live 651661249701266571 911525003 = p151_0 ++ p151_1 ++ p151_2 from by decide +kernel]
  simp only [List.all_append,checked151_0,checked151_1,checked151_2,Bool.and_self]
theorem donor151 {s x y z : Nat} (mark : Marked 24 s 651661249701266571 x y z) :
    LightExcluded s 24 651661249701266571 x y z := applyCheck pass151 mark
#print axioms donor151
end C24Far
