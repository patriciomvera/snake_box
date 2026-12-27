import Fast24
namespace C24Far
open C3Rows SnakeCross3PortColor C3Sat C3Extra
set_option maxRecDepth 40000
set_option maxHeartbeats 600000000
def p158_0 : List Key := [(658382564281861259, 0, 34, 59), (658382564281861259, 0, 59, 34), (658382564281861259, 25, 34, 59), (658382564281861259, 25, 59, 34)]
theorem checked158_0 : p158_0.all (fun (_,x,y,z) => !possible 658382564281861259 x y z) = true := by decide +kernel
def p158_1 : List Key := [(658382564281861259, 34, 0, 25), (658382564281861259, 34, 25, 0), (658382564281861259, 59, 0, 25), (658382564281861259, 59, 25, 0)]
theorem checked158_1 : p158_1.all (fun (_,x,y,z) => !possible 658382564281861259 x y z) = true := by decide +kernel
theorem pass158 : accepted 658382564281861259 911525003 = true := by
  refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel,?_⟩
  rw [show live 658382564281861259 911525003 = p158_0 ++ p158_1 from by decide +kernel]
  simp only [List.all_append,checked158_0,checked158_1,Bool.and_self]
theorem donor158 {s x y z : Nat} (mark : Marked 24 s 658382564281861259 x y z) :
    LightExcluded s 24 658382564281861259 x y z := applyCheck pass158 mark
#print axioms donor158
end C24Far
