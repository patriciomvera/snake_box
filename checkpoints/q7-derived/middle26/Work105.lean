import Chop4_0
import Chop4_70
import Chop4_140
import Chop4_210
import Chop4_280
import Chop4_350
import Chop4_420
import Chop4_490
import Chop5_0
namespace Q6TwoAxis.Pair26
def refs105 := Chop4_0R ++ Chop4_70R ++ Chop4_140R ++ Chop4_210R ++ Chop4_280R ++ Chop4_350R ++ Chop4_420R ++ Chop4_490R ++ Chop5_0R
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 30000 in
theorem work105 : certified 105 4 ids105 ts105 refs105 := by
  have l4 : Pool105_04L = Chop4_0L ++ Chop4_70L ++ Chop4_140L ++ Chop4_210L ++ Chop4_280L ++ Chop4_350L ++ Chop4_420L ++ Chop4_490L := by decide +kernel
  have l5 : Pool105_05L = Chop5_0L := by decide +kernel
  refine ⟨by decide +kernel,?_⟩
  change Block ids105 ts105 (menu 105 4) refs105
  simp only [menu,show (4 : ℤ) ≠ 1 by decide,show (4 : ℤ) ≠ 2 by decide,show (4 : ℤ) ≠ 3 by decide,if_false,options,Pool105_04,Pool105_05,Pool105_14,Pool105_15,l4,l5,List.flatMap_append,refs105,List.append_assoc]
  exact (combine Chop4_0 (combine Chop4_70 (combine Chop4_140 (combine Chop4_210 (combine Chop4_280 (combine Chop4_350 (combine Chop4_420 (combine Chop4_490 Chop5_0))))))))
#print axioms work105
end Q6TwoAxis.Pair26
