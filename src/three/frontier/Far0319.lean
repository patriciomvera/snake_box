import Fast24
namespace C24Far
open C3Rows SnakeCross3PortColor C3Sat C3Extra
set_option maxRecDepth 40000
set_option maxHeartbeats 600000000
def p319_0 : List Key := [(4640848572530574539, 0, 47, 62), (4640848572530574539, 0, 62, 47)]
theorem checked319_0 : p319_0.all (fun (_,x,y,z) => !possible 4640848572530574539 x y z) = true := by decide +kernel
def p319_1 : List Key := [(4640848572530574539, 20, 47, 62), (4640848572530574539, 20, 62, 47)]
theorem checked319_1 : p319_1.all (fun (_,x,y,z) => !possible 4640848572530574539 x y z) = true := by decide +kernel
def p319_2 : List Key := [(4640848572530574539, 47, 0, 20), (4640848572530574539, 47, 20, 0)]
theorem checked319_2 : p319_2.all (fun (_,x,y,z) => !possible 4640848572530574539 x y z) = true := by decide +kernel
def p319_3 : List Key := [(4640848572530574539, 62, 0, 20), (4640848572530574539, 62, 20, 0)]
theorem checked319_3 : p319_3.all (fun (_,x,y,z) => !possible 4640848572530574539 x y z) = true := by decide +kernel
theorem pass319 : accepted 4640848572530574539 1041253579 = true := by
  refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel,?_⟩
  rw [show live 4640848572530574539 1041253579 = p319_0 ++ p319_1 ++ p319_2 ++ p319_3 from by decide +kernel]
  simp only [List.all_append,checked319_0,checked319_1,checked319_2,checked319_3,Bool.and_self]
theorem donor319 {s x y z : Nat} (mark : Marked 24 s 4640848572530574539 x y z) :
    LightExcluded s 24 4640848572530574539 x y z := applyCheck pass319 mark
#print axioms donor319
end C24Far
