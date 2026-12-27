import Fast24
namespace C24Far
open C3Rows SnakeCross3PortColor C3Sat C3Extra
set_option maxRecDepth 40000
set_option maxHeartbeats 600000000
def p367_0 : List Key := [(5195863575638605963, 0, 34, 62), (5195863575638605963, 0, 62, 34), (5195863575638605963, 34, 0, 37)]
theorem checked367_0 : p367_0.all (fun (_,x,y,z) => !possible 5195863575638605963 x y z) = true := by decide +kernel
def p367_1 : List Key := [(5195863575638605963, 34, 37, 0), (5195863575638605963, 37, 34, 62), (5195863575638605963, 37, 62, 34)]
theorem checked367_1 : p367_1.all (fun (_,x,y,z) => !possible 5195863575638605963 x y z) = true := by decide +kernel
def p367_2 : List Key := [(5195863575638605963, 62, 0, 37), (5195863575638605963, 62, 37, 0)]
theorem checked367_2 : p367_2.all (fun (_,x,y,z) => !possible 5195863575638605963 x y z) = true := by decide +kernel
theorem pass367 : accepted 5195863575638605963 584106896409264267 = true := by
  refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel,?_⟩
  rw [show live 5195863575638605963 584106896409264267 = p367_0 ++ p367_1 ++ p367_2 from by decide +kernel]
  simp only [List.all_append,checked367_0,checked367_1,checked367_2,Bool.and_self]
theorem donor367 {s x y z : Nat} (mark : Marked 24 s 5195863575638605963 x y z) :
    LightExcluded s 24 5195863575638605963 x y z := applyCheck pass367 mark
#print axioms donor367
end C24Far
