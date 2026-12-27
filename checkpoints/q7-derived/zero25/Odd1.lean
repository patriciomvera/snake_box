import Grp1_0
import Grp1_15
import Grp1_30
import Grp1_45
import Grp1_60
import Grp1_75
import Grp1_90
namespace Q6TwoAxis.Pair26.Solo
def refs1 := Grp1_0R ++ Grp1_15R ++ Grp1_30R ++ Grp1_45R ++ Grp1_60R ++ Grp1_75R ++ Grp1_90R
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 30000 in
theorem work1 : certified 1 1 ids1 ts1 refs1 := by
  have e : options 1 4 2 = [] := by decide +kernel
  refine ⟨by decide +kernel,?_⟩
  change Block ids1 ts1 (extra 1 1) refs1
  simp only [extra,show (1 : ℤ) = 1 by rfl,if_true,show (3 : ℤ) ≠ 1 by decide,if_false,e,List.nil_append,List.append_nil]
  simp only [options,SetD1A,SetD1B,List.flatMap_append,refs1,List.append_assoc]
  exact (combine Grp1_0 (combine Grp1_15 (combine Grp1_30 (combine Grp1_45 (combine Grp1_60 (combine Grp1_75 Grp1_90))))))
#print axioms work1
end Q6TwoAxis.Pair26.Solo
