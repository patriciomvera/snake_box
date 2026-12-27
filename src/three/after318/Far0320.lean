import Fast24
namespace C24Far
open C3Rows SnakeCross3PortColor C3Sat C3Extra
set_option maxRecDepth 40000
set_option maxHeartbeats 600000000
def p320_0 : List Key := [(4640848574644503755, 0, 47, 62), (4640848574644503755, 0, 62, 47)]
theorem checked320_0 : p320_0.all (fun (_,x,y,z) => !possible 4640848574644503755 x y z) = true := by decide +kernel
def p320_1 : List Key := [(4640848574644503755, 20, 47, 62), (4640848574644503755, 20, 62, 47)]
theorem checked320_1 : p320_1.all (fun (_,x,y,z) => !possible 4640848574644503755 x y z) = true := by decide +kernel
def p320_2 : List Key := [(4640848574644503755, 47, 0, 20), (4640848574644503755, 47, 20, 0)]
theorem checked320_2 : p320_2.all (fun (_,x,y,z) => !possible 4640848574644503755 x y z) = true := by decide +kernel
def p320_3 : List Key := [(4640848574644503755, 62, 0, 20), (4640848574644503755, 62, 20, 0)]
theorem checked320_3 : p320_3.all (fun (_,x,y,z) => !possible 4640848574644503755 x y z) = true := by decide +kernel
theorem pass320 : accepted 4640848574644503755 3155182795 = true := by
  refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel,?_⟩
  rw [show live 4640848574644503755 3155182795 = p320_0 ++ p320_1 ++ p320_2 ++ p320_3 from by decide +kernel]
  simp only [List.all_append,checked320_0,checked320_1,checked320_2,checked320_3,Bool.and_self]
theorem donor320 {s x y z : Nat} (mark : Marked 24 s 4640848574644503755 x y z) :
    LightExcluded s 24 4640848574644503755 x y z := applyCheck pass320 mark
#print axioms donor320
end C24Far
