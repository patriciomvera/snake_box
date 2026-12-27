import Fast24
namespace C24Far
open C3Rows SnakeCross3PortColor C3Sat C3Extra
set_option maxRecDepth 40000
set_option maxHeartbeats 600000000
def p428_0 : List Key := [(5307575105605645451, 0, 56, 62), (5307575105605645451, 0, 62, 56)]
theorem checked428_0 : p428_0.all (fun (_,x,y,z) => !possible 5307575105605645451 x y z) = true := by decide +kernel
def p428_1 : List Key := [(5307575105605645451, 10, 56, 62), (5307575105605645451, 10, 62, 56)]
theorem checked428_1 : p428_1.all (fun (_,x,y,z) => !possible 5307575105605645451 x y z) = true := by decide +kernel
def p428_2 : List Key := [(5307575105605645451, 56, 0, 10), (5307575105605645451, 56, 10, 0)]
theorem checked428_2 : p428_2.all (fun (_,x,y,z) => !possible 5307575105605645451 x y z) = true := by decide +kernel
def p428_3 : List Key := [(5307575105605645451, 62, 0, 10), (5307575105605645451, 62, 10, 0)]
theorem checked428_3 : p428_3.all (fun (_,x,y,z) => !possible 5307575105605645451 x y z) = true := by decide +kernel
theorem pass428 : accepted 5307575105605645451 341095563 = true := by
  refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel,?_⟩
  rw [show live 5307575105605645451 341095563 = p428_0 ++ p428_1 ++ p428_2 ++ p428_3 from by decide +kernel]
  simp only [List.all_append,checked428_0,checked428_1,checked428_2,checked428_3,Bool.and_self]
theorem donor428 {s x y z : Nat} (mark : Marked 24 s 5307575105605645451 x y z) :
    LightExcluded s 24 5307575105605645451 x y z := applyCheck pass428 mark
#print axioms donor428
end C24Far
