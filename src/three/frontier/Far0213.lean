import Edge24
namespace C24Far
open C3Rows SnakeCross3PortColor C3Sat C3Extra
set_option maxRecDepth 40000
set_option maxHeartbeats 600000000
def p213_0 : List Key := [(1282147313156932747, 41, 0, 37), (1282147313156932747, 41, 37, 0), (1282147313156932747, 43, 0, 37)]
theorem checked213_0 : p213_0.all (fun (_,x,y,z) => !possible 1282147313156932747 x y z) = true := by decide +kernel
def p213_1 : List Key := [(1282147313156932747, 43, 37, 0)]
theorem checked213_1 : p213_1.all (fun (_,x,y,z) => !possible 1282147313156932747 x y z) = true := by decide +kernel
theorem pass213 : acceptedEdge 1282147313156932747 1282136318040654987 = true := by
  refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel,?_⟩
  rw [show interior 1282147313156932747 1282136318040654987 = p213_0 ++ p213_1 from by decide +kernel]
  simp only [List.all_append,checked213_0,checked213_1,Bool.and_self]
theorem donor213 {s x y z : Nat} (mark : Marked 24 s 1282147313156932747 x y z) :
    LightExcluded s 24 1282147313156932747 x y z := applyEdge pass213 mark
#print axioms donor213
end C24Far
