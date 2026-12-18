import Fast24
namespace C24Far
open C3Rows SnakeCross3PortColor C3Sat C3Extra
set_option maxRecDepth 40000
set_option maxHeartbeats 600000000
def p294_0 : List Key := [(2979735009738674315, 0, 34, 56), (2979735009738674315, 0, 56, 34), (2979735009738674315, 34, 0, 49)]
theorem checked294_0 : p294_0.all (fun (_,x,y,z) => !possible 2979735009738674315 x y z) = true := by decide +kernel
def p294_1 : List Key := [(2979735009738674315, 34, 49, 0), (2979735009738674315, 49, 34, 56)]
theorem checked294_1 : p294_1.all (fun (_,x,y,z) => !possible 2979735009738674315 x y z) = true := by decide +kernel
def p294_2 : List Key := [(2979735009738674315, 49, 56, 34), (2979735009738674315, 56, 0, 49), (2979735009738674315, 56, 49, 0)]
theorem checked294_2 : p294_2.all (fun (_,x,y,z) => !possible 2979735009738674315 x y z) = true := by decide +kernel
theorem pass294 : accepted 2979735009738674315 2907671900962738315 = true := by
  refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel,?_⟩
  rw [show live 2979735009738674315 2907671900962738315 = p294_0 ++ p294_1 ++ p294_2 from by decide +kernel]
  simp only [List.all_append,checked294_0,checked294_1,checked294_2,Bool.and_self]
theorem donor294 {s x y z : Nat} (mark : Marked 24 s 2979735009738674315 x y z) :
    LightExcluded s 24 2979735009738674315 x y z := applyCheck pass294 mark
#print axioms donor294
end C24Far
