import Fast24
namespace C24Far
open C3Rows SnakeCross3PortColor C3Sat C3Extra
set_option maxRecDepth 40000
set_option maxHeartbeats 600000000
def p150_0 : List Key := [(651661249434928267, 0, 34, 56), (651661249434928267, 0, 56, 34), (651661249434928267, 25, 34, 56)]
theorem checked150_0 : p150_0.all (fun (_,x,y,z) => !possible 651661249434928267 x y z) = true := by decide +kernel
def p150_1 : List Key := [(651661249434928267, 25, 56, 34), (651661249434928267, 34, 0, 25), (651661249434928267, 34, 25, 0), (651661249434928267, 56, 0, 25)]
theorem checked150_1 : p150_1.all (fun (_,x,y,z) => !possible 651661249434928267 x y z) = true := by decide +kernel
def p150_2 : List Key := [(651661249434928267, 56, 25, 0)]
theorem checked150_2 : p150_2.all (fun (_,x,y,z) => !possible 651661249434928267 x y z) = true := by decide +kernel
theorem pass150 : accepted 651661249434928267 645186699 = true := by
  refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel,?_⟩
  rw [show live 651661249434928267 645186699 = p150_0 ++ p150_1 ++ p150_2 from by decide +kernel]
  simp only [List.all_append,checked150_0,checked150_1,checked150_2,Bool.and_self]
theorem donor150 {s x y z : Nat} (mark : Marked 24 s 651661249434928267 x y z) :
    LightExcluded s 24 651661249434928267 x y z := applyCheck pass150 mark
#print axioms donor150
end C24Far
