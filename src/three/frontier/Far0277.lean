import Fast24
namespace C24Far
open C3Rows SnakeCross3PortColor C3Sat C3Extra
set_option maxRecDepth 40000
set_option maxHeartbeats 600000000
def p277_0 : List Key := [(2561814197865321611, 0, 12, 22), (2561814197865321611, 0, 22, 12), (2561814197865321611, 12, 0, 55)]
theorem checked277_0 : p277_0.all (fun (_,x,y,z) => !possible 2561814197865321611 x y z) = true := by decide +kernel
def p277_1 : List Key := [(2561814197865321611, 12, 55, 0), (2561814197865321611, 22, 0, 55), (2561814197865321611, 22, 55, 0)]
theorem checked277_1 : p277_1.all (fun (_,x,y,z) => !possible 2561814197865321611 x y z) = true := by decide +kernel
def p277_2 : List Key := [(2561814197865321611, 55, 12, 22), (2561814197865321611, 55, 22, 12)]
theorem checked277_2 : p277_2.all (fun (_,x,y,z) => !possible 2561814197865321611 x y z) = true := by decide +kernel
theorem pass277 : accepted 2561814197865321611 2561814197591639179 = true := by
  refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel,?_⟩
  rw [show live 2561814197865321611 2561814197591639179 = p277_0 ++ p277_1 ++ p277_2 from by decide +kernel]
  simp only [List.all_append,checked277_0,checked277_1,checked277_2,Bool.and_self]
theorem donor277 {s x y z : Nat} (mark : Marked 24 s 2561814197865321611 x y z) :
    LightExcluded s 24 2561814197865321611 x y z := applyCheck pass277 mark
#print axioms donor277
end C24Far
