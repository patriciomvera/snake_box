import Fast24
namespace C24Far
open C3Rows SnakeCross3PortColor C3Sat C3Extra
set_option maxRecDepth 40000
set_option maxHeartbeats 600000000
def p240_0 : List Key := [(1804565024416777355, 0, 34, 41), (1804565024416777355, 0, 41, 34), (1804565024416777355, 25, 34, 41)]
theorem checked240_0 : p240_0.all (fun (_,x,y,z) => !possible 1804565024416777355 x y z) = true := by decide +kernel
def p240_1 : List Key := [(1804565024416777355, 25, 41, 34), (1804565024416777355, 34, 0, 25), (1804565024416777355, 34, 25, 0)]
theorem checked240_1 : p240_1.all (fun (_,x,y,z) => !possible 1804565024416777355 x y z) = true := by decide +kernel
def p240_2 : List Key := [(1804565024416777355, 41, 0, 25), (1804565024416777355, 41, 25, 0)]
theorem checked240_2 : p240_2.all (fun (_,x,y,z) => !possible 1804565024416777355 x y z) = true := by decide +kernel
theorem pass240 : accepted 1804565024416777355 645186699 = true := by
  refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel,?_⟩
  rw [show live 1804565024416777355 645186699 = p240_0 ++ p240_1 ++ p240_2 from by decide +kernel]
  simp only [List.all_append,checked240_0,checked240_1,checked240_2,Bool.and_self]
theorem donor240 {s x y z : Nat} (mark : Marked 24 s 1804565024416777355 x y z) :
    LightExcluded s 24 1804565024416777355 x y z := applyCheck pass240 mark
#print axioms donor240
end C24Far
