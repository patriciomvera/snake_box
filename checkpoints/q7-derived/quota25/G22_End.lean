import Check22
import G22_K0
import G22_K1
import G22_K2
import G22_K3
import G22_K4
import G22_K5
import G22_K6
import G22_K7
import G22_K8
import G22_K9
import G22_K10
import G22_K11
import G22_K12
import G22_K13
import G22_K14
import G22_K15
import G22_K16
import G22_K17
import G22_K18
import G22_K19
import G22_K20
import G22_K21
import G22_K22
import G22_K23
import G22_K24
namespace Q6TwoAxis.Mid25.D22
open Stabilizer Cert26.L.Pair25
set_option maxHeartbeats 90000000
set_option maxRecDepth 30000
theorem gridOK : certified 22 3 leftIds iso22 ((clues0) ++ (clues1 ++ clues2 ++ clues3 ++ clues4 ++ clues5 ++ clues6 ++ clues7 ++ clues8 ++ clues9 ++ clues10 ++ clues11 ++ clues12 ++ clues13 ++ clues14 ++ clues15 ++ clues16 ++ clues17 ++ clues18 ++ clues19 ++ clues20 ++ clues21 ++ clues22 ++ clues23 ++ clues24)) := by
  refine ⟨groupOK,?_⟩
  rw [menu,if_neg (by decide),if_neg (by decide),if_pos (by decide)]
  unfold options
  rw [leftOK0,rightOK0,leftOK1,rightOK1]
  exact joinGrid piece0 (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together piece1 piece2) piece3) piece4) piece5) piece6) piece7) piece8) piece9) piece10) piece11) piece12) piece13) piece14) piece15) piece16) piece17) piece18) piece19) piece20) piece21) piece22) piece23) piece24)

theorem route22 : RoutedChart 22 3 :=
  completeChart _ _ _ _ _ (by decide) pass22 gridOK
#print axioms route22
end Q6TwoAxis.Mid25.D22
