import Fast24
namespace C24Far
open C3Rows SnakeCross3PortColor C3Sat C3Extra
set_option maxRecDepth 40000
set_option maxHeartbeats 600000000
def p226_0 : List Key := [(1282169526452277387, 0, 18, 25), (1282169526452277387, 0, 25, 18), (1282169526452277387, 18, 0, 37)]
theorem checked226_0 : p226_0.all (fun (_,x,y,z) => !possible 1282169526452277387 x y z) = true := by decide +kernel
def p226_1 : List Key := [(1282169526452277387, 18, 37, 0), (1282169526452277387, 25, 0, 37), (1282169526452277387, 25, 37, 0), (1282169526452277387, 37, 18, 25), (1282169526452277387, 37, 25, 18)]
theorem checked226_1 : p226_1.all (fun (_,x,y,z) => !possible 1282169526452277387 x y z) = true := by decide +kernel
theorem pass226 : accepted 1282169526452277387 1282169526217134219 = true := by
  refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel,?_⟩
  rw [show live 1282169526452277387 1282169526217134219 = p226_0 ++ p226_1 from by decide +kernel]
  simp only [List.all_append,checked226_0,checked226_1,Bool.and_self]
theorem donor226 {s x y z : Nat} (mark : Marked 24 s 1282169526452277387 x y z) :
    LightExcluded s 24 1282169526452277387 x y z := applyCheck pass226 mark
#print axioms donor226
end C24Far
