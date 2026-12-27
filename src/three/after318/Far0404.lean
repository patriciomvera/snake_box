import Fast24
namespace C24Far
open C3Rows SnakeCross3PortColor C3Sat C3Extra
set_option maxRecDepth 40000
set_option maxHeartbeats 600000000
def p404_0 : List Key := [(5272944887509070987, 0, 10, 41), (5272944887509070987, 0, 41, 10)]
theorem checked404_0 : p404_0.all (fun (_,x,y,z) => !possible 5272944887509070987 x y z) = true := by decide +kernel
def p404_1 : List Key := [(5272944887509070987, 10, 0, 62), (5272944887509070987, 10, 62, 0)]
theorem checked404_1 : p404_1.all (fun (_,x,y,z) => !possible 5272944887509070987 x y z) = true := by decide +kernel
def p404_2 : List Key := [(5272944887509070987, 41, 0, 62), (5272944887509070987, 41, 62, 0), (5272944887509070987, 62, 10, 41), (5272944887509070987, 62, 41, 10)]
theorem checked404_2 : p404_2.all (fun (_,x,y,z) => !possible 5272944887509070987 x y z) = true := by decide +kernel
theorem pass404 : accepted 5272944887509070987 4620764067734270091 = true := by
  refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel,?_⟩
  rw [show live 5272944887509070987 4620764067734270091 = p404_0 ++ p404_1 ++ p404_2 from by decide +kernel]
  simp only [List.all_append,checked404_0,checked404_1,checked404_2,Bool.and_self]
theorem donor404 {s x y z : Nat} (mark : Marked 24 s 5272944887509070987 x y z) :
    LightExcluded s 24 5272944887509070987 x y z := applyCheck pass404 mark
#print axioms donor404
end C24Far
