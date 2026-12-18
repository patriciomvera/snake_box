import Edge24
namespace C24Far
open C3Rows SnakeCross3PortColor C3Sat C3Extra
set_option maxRecDepth 40000
set_option maxHeartbeats 600000000
def p281_0 : List Key := [(2893311333859640459, 20, 0, 59), (2893311333859640459, 20, 59, 0)]
theorem checked281_0 : p281_0.all (fun (_,x,y,z) => !possible 2893311333859640459 x y z) = true := by decide +kernel
def p281_1 : List Key := [(2893311333859640459, 22, 0, 59), (2893311333859640459, 22, 59, 0)]
theorem checked281_1 : p281_1.all (fun (_,x,y,z) => !possible 2893311333859640459 x y z) = true := by decide +kernel
theorem pass281 : acceptedEdge 2893311333859640459 2893311333854397579 = true := by
  refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel,?_⟩
  rw [show interior 2893311333859640459 2893311333854397579 = p281_0 ++ p281_1 from by decide +kernel]
  simp only [List.all_append,checked281_0,checked281_1,Bool.and_self]
theorem donor281 {s x y z : Nat} (mark : Marked 24 s 2893311333859640459 x y z) :
    LightExcluded s 24 2893311333859640459 x y z := applyEdge pass281 mark
#print axioms donor281
end C24Far
