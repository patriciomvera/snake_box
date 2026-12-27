import Light26
namespace Q7Extend
open C3Rows SnakeCross3PortColor C3Sat C3Extra
set_option maxRecDepth 40000
set_option maxHeartbeats 600000000
def p5_0 : List Key := [(13878729919447748747, 0, 45, 62), (13878729919447748747, 0, 62, 45), (13878729919447748747, 22, 45, 62)]
theorem checked5_0 : p5_0.all (fun (_,x,y,z) => !possible 13878729919447748747 x y z) = true := by decide +kernel
def p5_1 : List Key := [(13878729919447748747, 22, 62, 45), (13878729919447748747, 45, 0, 22), (13878729919447748747, 45, 22, 0)]
theorem checked5_1 : p5_1.all (fun (_,x,y,z) => !possible 13878729919447748747 x y z) = true := by decide +kernel
def p5_2 : List Key := [(13878729919447748747, 62, 0, 22), (13878729919447748747, 62, 22, 0)]
theorem checked5_2 : p5_2.all (fun (_,x,y,z) => !possible 13878729919447748747 x y z) = true := by decide +kernel
theorem pass5 : accepted 13878729919447748747 1044697227 = true := by
  refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel,?_⟩
  rw [show live 13878729919447748747 1044697227 = p5_0 ++ p5_1 ++ p5_2 from by decide +kernel]
  simp only [List.all_append,checked5_0,checked5_1,checked5_2,Bool.and_self]
theorem donor5 {s x y z : Nat} (mark : Marked 26 s 13878729919447748747 x y z) :
    LightExcluded 0 22 13878729919447748747 x y z := applyCheck pass5 mark
#print axioms donor5
end Q7Extend
