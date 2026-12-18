import Fast24
namespace C24Far
open C3Rows SnakeCross3PortColor C3Sat C3Extra
set_option maxRecDepth 40000
set_option maxHeartbeats 600000000
def p351_0 : List Key := [(4856724488349577419, 0, 36, 47), (4856724488349577419, 0, 47, 36)]
theorem checked351_0 : p351_0.all (fun (_,x,y,z) => !possible 4856724488349577419 x y z) = true := by decide +kernel
def p351_1 : List Key := [(4856724488349577419, 36, 0, 62), (4856724488349577419, 36, 62, 0)]
theorem checked351_1 : p351_1.all (fun (_,x,y,z) => !possible 4856724488349577419 x y z) = true := by decide +kernel
def p351_2 : List Key := [(4856724488349577419, 47, 0, 62), (4856724488349577419, 47, 62, 0)]
theorem checked351_2 : p351_2.all (fun (_,x,y,z) => !possible 4856724488349577419 x y z) = true := by decide +kernel
def p351_3 : List Key := [(4856724488349577419, 62, 36, 47), (4856724488349577419, 62, 47, 36)]
theorem checked351_3 : p351_3.all (fun (_,x,y,z) => !possible 4856724488349577419 x y z) = true := by decide +kernel
theorem pass351 : accepted 4856724488349577419 4630826319729684683 = true := by
  refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel,?_⟩
  rw [show live 4856724488349577419 4630826319729684683 = p351_0 ++ p351_1 ++ p351_2 ++ p351_3 from by decide +kernel]
  simp only [List.all_append,checked351_0,checked351_1,checked351_2,checked351_3,Bool.and_self]
theorem donor351 {s x y z : Nat} (mark : Marked 24 s 4856724488349577419 x y z) :
    LightExcluded s 24 4856724488349577419 x y z := applyCheck pass351 mark
#print axioms donor351
end C24Far
