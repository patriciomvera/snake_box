import Grp22_0
import Grp22_4
import Grp22_8
import Grp22_12
import Grp22_16
import Grp22_20
namespace Q6TwoAxis.Pair26.Solo
def refs22 := Grp22_0R ++ Grp22_4R ++ Grp22_8R ++ Grp22_12R ++ Grp22_16R ++ Grp22_20R
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 30000 in
theorem work22 : certified 22 3 ids22 ts22 refs22 := by
  have e : options 22 3 5 = [] := by decide +kernel
  refine ⟨by decide +kernel,?_⟩
  change Block ids22 ts22 (extra 22 3) refs22
  simp only [extra,show (3 : ℤ) = 3 by rfl,if_true,show (3 : ℤ) ≠ 1 by decide,if_false,e,List.nil_append,List.append_nil]
  simp only [options,SetD22A,SetD22B,List.flatMap_append,refs22,List.append_assoc]
  exact (combine Grp22_0 (combine Grp22_4 (combine Grp22_8 (combine Grp22_12 (combine Grp22_16 Grp22_20)))))
#print axioms work22
end Q6TwoAxis.Pair26.Solo
