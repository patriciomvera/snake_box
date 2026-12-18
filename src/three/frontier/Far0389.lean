import Fast24
namespace C24Far
open C3Rows SnakeCross3PortColor C3Sat C3Extra
set_option maxRecDepth 40000
set_option maxHeartbeats 600000000
def p389_0 : List Key := [(5270631532224099467, 62, 0, 10), (5270631532224099467, 62, 10, 0)]
theorem checked389_0 : p389_0.all (fun (_,x,y,z) => !possible 5270631532224099467 x y z) = true := by decide +kernel
theorem pass389 : accepted 5270631532224099467 658945513796711563 = true := by
  refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel,?_⟩
  rw [show live 5270631532224099467 658945513796711563 = p389_0 from by decide +kernel]
  exact checked389_0
theorem donor389 {s x y z : Nat} (mark : Marked 24 s 5270631532224099467 x y z) :
    LightExcluded s 24 5270631532224099467 x y z := applyCheck pass389 mark
#print axioms donor389
end C24Far
