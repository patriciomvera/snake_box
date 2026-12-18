import Light26
namespace Q7Extend
open C3Rows SnakeCross3PortColor C3Sat C3Extra
set_option maxRecDepth 40000
set_option maxHeartbeats 600000000
def p14_0 : List Key := [(14494073920542782603, 25, 0, 10), (14494073920542782603, 25, 10, 0)]
theorem checked14_0 : p14_0.all (fun (_,x,y,z) => !possible 14494073920542782603 x y z) = true := by decide +kernel
theorem pass14 : accepted 14494073920542782603 14494073920509228171 = true := by
  refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel,?_⟩
  rw [show live 14494073920542782603 14494073920509228171 = p14_0 from by decide +kernel]
  exact checked14_0
theorem donor14 {s x y z : Nat} (mark : Marked 26 s 14494073920542782603 x y z) :
    LightExcluded 0 22 14494073920542782603 x y z := applyCheck pass14 mark
#print axioms donor14
end Q7Extend
