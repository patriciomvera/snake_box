import Fast24
namespace C24Far
open C3Rows SnakeCross3PortColor C3Sat C3Extra
set_option maxRecDepth 40000
set_option maxHeartbeats 600000000
def p321_0 : List Key := [(4642818897367549131, 0, 47, 62), (4642818897367549131, 0, 62, 47)]
theorem checked321_0 : p321_0.all (fun (_,x,y,z) => !possible 4642818897367549131 x y z) = true := by decide +kernel
def p321_1 : List Key := [(4642818897367549131, 20, 47, 62), (4642818897367549131, 20, 62, 47)]
theorem checked321_1 : p321_1.all (fun (_,x,y,z) => !possible 4642818897367549131 x y z) = true := by decide +kernel
def p321_2 : List Key := [(4642818897367549131, 47, 0, 20), (4642818897367549131, 47, 20, 0)]
theorem checked321_2 : p321_2.all (fun (_,x,y,z) => !possible 4642818897367549131 x y z) = true := by decide +kernel
def p321_3 : List Key := [(4642818897367549131, 62, 0, 20), (4642818897367549131, 62, 20, 0)]
theorem checked321_3 : p321_3.all (fun (_,x,y,z) => !possible 4642818897367549131 x y z) = true := by decide +kernel
theorem pass321 : accepted 4642818897367549131 1041253579 = true := by
  refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel,?_⟩
  rw [show live 4642818897367549131 1041253579 = p321_0 ++ p321_1 ++ p321_2 ++ p321_3 from by decide +kernel]
  simp only [List.all_append,checked321_0,checked321_1,checked321_2,checked321_3,Bool.and_self]
theorem donor321 {s x y z : Nat} (mark : Marked 24 s 4642818897367549131 x y z) :
    LightExcluded s 24 4642818897367549131 x y z := applyCheck pass321 mark
#print axioms donor321
end C24Far
