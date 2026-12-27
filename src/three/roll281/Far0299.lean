import Fast24
namespace C24Far
open C3Rows SnakeCross3PortColor C3Sat C3Extra
set_option maxRecDepth 40000
set_option maxHeartbeats 600000000
def p299_0 : List Key := [(3000817183129388171, 0, 22, 55), (3000817183129388171, 0, 55, 22)]
theorem checked299_0 : p299_0.all (fun (_,x,y,z) => !possible 3000817183129388171 x y z) = true := by decide +kernel
def p299_1 : List Key := [(3000817183129388171, 22, 0, 36), (3000817183129388171, 22, 36, 0)]
theorem checked299_1 : p299_1.all (fun (_,x,y,z) => !possible 3000817183129388171 x y z) = true := by decide +kernel
def p299_2 : List Key := [(3000817183129388171, 36, 22, 55), (3000817183129388171, 36, 55, 22)]
theorem checked299_2 : p299_2.all (fun (_,x,y,z) => !possible 3000817183129388171 x y z) = true := by decide +kernel
def p299_3 : List Key := [(3000817183129388171, 55, 0, 36), (3000817183129388171, 55, 36, 0)]
theorem checked299_3 : p299_3.all (fun (_,x,y,z) => !possible 3000817183129388171 x y z) = true := by decide +kernel
theorem pass299 : accepted 3000817183129388171 649938176831440011 = true := by
  refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel,?_⟩
  rw [show live 3000817183129388171 649938176831440011 = p299_0 ++ p299_1 ++ p299_2 ++ p299_3 from by decide +kernel]
  simp only [List.all_append,checked299_0,checked299_1,checked299_2,checked299_3,Bool.and_self]
theorem donor299 {s x y z : Nat} (mark : Marked 24 s 3000817183129388171 x y z) :
    LightExcluded s 24 3000817183129388171 x y z := applyCheck pass299 mark
#print axioms donor299
end C24Far
