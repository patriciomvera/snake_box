import Grp8201_0
namespace Q6TwoAxis.Pair26.Solo
def refs8201 := Grp8201_0R
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 30000 in
theorem work8201 : certified 8201 3 ids8201 ts8201 refs8201 := by
  have e : options 8201 5 3 = [] := by decide +kernel
  refine ⟨by decide +kernel,?_⟩
  change Block ids8201 ts8201 (extra 8201 3) refs8201
  simp only [extra,show (3 : ℤ) = 3 by rfl,if_true,show (3 : ℤ) ≠ 1 by decide,if_false,e,List.nil_append,List.append_nil]
  simp only [options,SetD8201A,SetD8201B,List.flatMap_append,refs8201,List.append_assoc]
  exact Grp8201_0
#print axioms work8201
end Q6TwoAxis.Pair26.Solo
