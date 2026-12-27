import Fast24
namespace C24Far
open C3Rows SnakeCross3PortColor C3Sat C3Extra
set_option maxRecDepth 40000
set_option maxHeartbeats 600000000
def p106_0 : List Key := [(264901284653470859, 0, 22, 38), (264901284653470859, 0, 38, 22), (264901284653470859, 22, 0, 53)]
theorem checked106_0 : p106_0.all (fun (_,x,y,z) => !possible 264901284653470859 x y z) = true := by decide +kernel
def p106_1 : List Key := [(264901284653470859, 22, 53, 0), (264901284653470859, 38, 0, 53), (264901284653470859, 38, 53, 0), (264901284653470859, 53, 22, 38)]
theorem checked106_1 : p106_1.all (fun (_,x,y,z) => !possible 264901284653470859 x y z) = true := by decide +kernel
def p106_2 : List Key := [(264901284653470859, 53, 38, 22)]
theorem checked106_2 : p106_2.all (fun (_,x,y,z) => !possible 264901284653470859 x y z) = true := by decide +kernel
theorem pass106 : accepted 264901284653470859 264883348596360331 = true := by
  refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel,?_⟩
  rw [show live 264901284653470859 264883348596360331 = p106_0 ++ p106_1 ++ p106_2 from by decide +kernel]
  simp only [List.all_append,checked106_0,checked106_1,checked106_2,Bool.and_self]
theorem donor106 {s x y z : Nat} (mark : Marked 24 s 264901284653470859 x y z) :
    LightExcluded s 24 264901284653470859 x y z := applyCheck pass106 mark
#print axioms donor106
end C24Far
