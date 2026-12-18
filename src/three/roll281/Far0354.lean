import Fast24
namespace C24Far
open C3Rows SnakeCross3PortColor C3Sat C3Extra
set_option maxRecDepth 40000
set_option maxHeartbeats 600000000
def p354_0 : List Key := [(4858448451482964171, 0, 51, 62), (4858448451482964171, 0, 62, 51), (4858448451482964171, 26, 51, 62), (4858448451482964171, 26, 62, 51)]
theorem checked354_0 : p354_0.all (fun (_,x,y,z) => !possible 4858448451482964171 x y z) = true := by decide +kernel
def p354_1 : List Key := [(4858448451482964171, 51, 0, 26), (4858448451482964171, 51, 26, 0), (4858448451482964171, 62, 0, 26)]
theorem checked354_1 : p354_1.all (fun (_,x,y,z) => !possible 4858448451482964171 x y z) = true := by decide +kernel
def p354_2 : List Key := [(4858448451482964171, 62, 26, 0)]
theorem checked354_2 : p354_2.all (fun (_,x,y,z) => !possible 4858448451482964171 x y z) = true := by decide +kernel
theorem pass354 : accepted 4858448451482964171 225370334825566411 = true := by
  refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel,?_⟩
  rw [show live 4858448451482964171 225370334825566411 = p354_0 ++ p354_1 ++ p354_2 from by decide +kernel]
  simp only [List.all_append,checked354_0,checked354_1,checked354_2,Bool.and_self]
theorem donor354 {s x y z : Nat} (mark : Marked 24 s 4858448451482964171 x y z) :
    LightExcluded s 24 4858448451482964171 x y z := applyCheck pass354 mark
#print axioms donor354
end C24Far
