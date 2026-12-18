import Fast24
namespace C24Far
open C3Rows SnakeCross3PortColor C3Sat C3Extra
set_option maxRecDepth 40000
set_option maxHeartbeats 600000000
def p379_0 : List Key := [(5263417621540537483, 0, 56, 62), (5263417621540537483, 0, 62, 56)]
theorem checked379_0 : p379_0.all (fun (_,x,y,z) => !possible 5263417621540537483 x y z) = true := by decide +kernel
def p379_1 : List Key := [(5263417621540537483, 10, 56, 62), (5263417621540537483, 10, 62, 56)]
theorem checked379_1 : p379_1.all (fun (_,x,y,z) => !possible 5263417621540537483 x y z) = true := by decide +kernel
def p379_2 : List Key := [(5263417621540537483, 56, 0, 10), (5263417621540537483, 56, 10, 0)]
theorem checked379_2 : p379_2.all (fun (_,x,y,z) => !possible 5263417621540537483 x y z) = true := by decide +kernel
def p379_3 : List Key := [(5263417621540537483, 62, 0, 10), (5263417621540537483, 62, 10, 0)]
theorem checked379_3 : p379_3.all (fun (_,x,y,z) => !possible 5263417621540537483 x y z) = true := by decide +kernel
theorem pass379 : accepted 5263417621540537483 2759099531 = true := by
  refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel,?_⟩
  rw [show live 5263417621540537483 2759099531 = p379_0 ++ p379_1 ++ p379_2 ++ p379_3 from by decide +kernel]
  simp only [List.all_append,checked379_0,checked379_1,checked379_2,checked379_3,Bool.and_self]
theorem donor379 {s x y z : Nat} (mark : Marked 24 s 5263417621540537483 x y z) :
    LightExcluded s 24 5263417621540537483 x y z := applyCheck pass379 mark
#print axioms donor379
end C24Far
