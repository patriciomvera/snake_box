import Light26
namespace Q7Extend
open C3Rows SnakeCross3PortColor C3Sat C3Extra
set_option maxRecDepth 40000
set_option maxHeartbeats 600000000
def p13_0 : List Key := [(14059830324736848075, 0, 27, 62), (14059830324736848075, 0, 62, 27), (14059830324736848075, 27, 0, 37), (14059830324736848075, 27, 37, 0), (14059830324736848075, 37, 27, 62), (14059830324736848075, 37, 62, 27), (14059830324736848075, 62, 0, 37)]
theorem checked13_0 : p13_0.all (fun (_,x,y,z) => !possible 14059830324736848075 x y z) = true := by decide +kernel
def p13_1 : List Key := [(14059830324736848075, 62, 37, 0)]
theorem checked13_1 : p13_1.all (fun (_,x,y,z) => !possible 14059830324736848075 x y z) = true := by decide +kernel
theorem pass13 : accepted 14059830324736848075 4503806325846219 = true := by
  refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel,?_⟩
  rw [show live 14059830324736848075 4503806325846219 = p13_0 ++ p13_1 from by decide +kernel]
  simp only [List.all_append,checked13_0,checked13_1,Bool.and_self]
theorem donor13 {s x y z : Nat} (mark : Marked 26 s 14059830324736848075 x y z) :
    LightExcluded 0 22 14059830324736848075 x y z := applyCheck pass13 mark
#print axioms donor13
end Q7Extend
