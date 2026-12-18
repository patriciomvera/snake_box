import Fast24
namespace C24Far
open C3Rows SnakeCross3PortColor C3Sat C3Extra
set_option maxRecDepth 40000
set_option maxHeartbeats 600000000
def p199_0 : List Key := [(1255974538367247499, 0, 20, 56), (1255974538367247499, 0, 56, 20), (1255974538367247499, 20, 0, 41), (1255974538367247499, 20, 41, 0)]
theorem checked199_0 : p199_0.all (fun (_,x,y,z) => !possible 1255974538367247499 x y z) = true := by decide +kernel
def p199_1 : List Key := [(1255974538367247499, 41, 20, 56), (1255974538367247499, 41, 56, 20), (1255974538367247499, 56, 0, 41)]
theorem checked199_1 : p199_1.all (fun (_,x,y,z) => !possible 1255974538367247499 x y z) = true := by decide +kernel
def p199_2 : List Key := [(1255974538367247499, 56, 41, 0)]
theorem checked199_2 : p199_2.all (fun (_,x,y,z) => !possible 1255974538367247499 x y z) = true := by decide +kernel
theorem pass199 : accepted 1255974538367247499 15393934582923 = true := by
  refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel,?_⟩
  rw [show live 1255974538367247499 15393934582923 = p199_0 ++ p199_1 ++ p199_2 from by decide +kernel]
  simp only [List.all_append,checked199_0,checked199_1,checked199_2,Bool.and_self]
theorem donor199 {s x y z : Nat} (mark : Marked 24 s 1255974538367247499 x y z) :
    LightExcluded s 24 1255974538367247499 x y z := applyCheck pass199 mark
#print axioms donor199
end C24Far
