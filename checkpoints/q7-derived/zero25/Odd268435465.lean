import Grp268435465_0
namespace Q6TwoAxis.Pair26.Solo
def refs268435465 := Grp268435465_0R
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 30000 in
theorem work268435465 : certified 268435465 3 ids268435465 ts268435465 refs268435465 := by
  have e : options 268435465 5 3 = [] := by decide +kernel
  refine ⟨by decide +kernel,?_⟩
  change Block ids268435465 ts268435465 (extra 268435465 3) refs268435465
  simp only [extra,show (3 : ℤ) = 3 by rfl,if_true,show (3 : ℤ) ≠ 1 by decide,if_false,e,List.nil_append,List.append_nil]
  simp only [options,SetD268435465A,SetD268435465B,List.flatMap_append,refs268435465,List.append_assoc]
  exact Grp268435465_0
#print axioms work268435465
end Q6TwoAxis.Pair26.Solo
