import Fast24
namespace C24Far
open C3Rows SnakeCross3PortColor C3Sat C3Extra
set_option maxRecDepth 40000
set_option maxHeartbeats 600000000
def p99_0 : List Key := [(263828297133367435, 0, 48, 51)]
theorem checked99_0 : p99_0.all (fun (_,x,y,z) => !possible 263828297133367435 x y z) = true := by decide +kernel
def p99_1 : List Key := [(263828297133367435, 0, 51, 48)]
theorem checked99_1 : p99_1.all (fun (_,x,y,z) => !possible 263828297133367435 x y z) = true := by decide +kernel
def p99_2 : List Key := [(263828297133367435, 27, 48, 51)]
theorem checked99_2 : p99_2.all (fun (_,x,y,z) => !possible 263828297133367435 x y z) = true := by decide +kernel
def p99_3 : List Key := [(263828297133367435, 27, 51, 48)]
theorem checked99_3 : p99_3.all (fun (_,x,y,z) => !possible 263828297133367435 x y z) = true := by decide +kernel
def p99_4 : List Key := [(263828297133367435, 48, 0, 27), (263828297133367435, 48, 27, 0), (263828297133367435, 51, 0, 27)]
theorem checked99_4 : p99_4.all (fun (_,x,y,z) => !possible 263828297133367435 x y z) = true := by decide +kernel
def p99_5 : List Key := [(263828297133367435, 51, 27, 0)]
theorem checked99_5 : p99_5.all (fun (_,x,y,z) => !possible 263828297133367435 x y z) = true := by decide +kernel
theorem pass99 : accepted 263828297133367435 1012179083 = true := by
  refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel,?_⟩
  rw [show live 263828297133367435 1012179083 = p99_0 ++ p99_1 ++ p99_2 ++ p99_3 ++ p99_4 ++ p99_5 from by decide +kernel]
  simp only [List.all_append,checked99_0,checked99_1,checked99_2,checked99_3,checked99_4,checked99_5,Bool.and_self]
theorem donor99 {s x y z : Nat} (mark : Marked 24 s 263828297133367435 x y z) :
    LightExcluded s 24 263828297133367435 x y z := applyCheck pass99 mark
#print axioms donor99
end C24Far
