import Check8201
import G8201_K0
import G8201_K1
import G8201_K2
import G8201_K3
import G8201_K4
import G8201_K5
import G8201_K6
import G8201_K7
import G8201_K8
import G8201_K9
import G8201_K10
import G8201_K11
import G8201_K12
import G8201_K13
import G8201_K14
import G8201_K15
import G8201_K16
import G8201_K17
import G8201_K18
import G8201_K19
import G8201_K20
import G8201_K21
import G8201_K22
import G8201_K23
import G8201_K24
import G8201_K25
import G8201_K26
import G8201_K27
import G8201_K28
import G8201_K29
import G8201_K30
import G8201_K31
import G8201_K32
import G8201_K33
namespace Q6TwoAxis.Mid25.D8201
open Stabilizer Cert26.L.Pair25
set_option maxHeartbeats 90000000
set_option maxRecDepth 30000
theorem gridOK : certified 8201 3 leftIds iso8201 ((clues0 ++ clues1 ++ clues2 ++ clues3 ++ clues4 ++ clues5 ++ clues6 ++ clues7 ++ clues8 ++ clues9 ++ clues10 ++ clues11 ++ clues12 ++ clues13 ++ clues14 ++ clues15 ++ clues16 ++ clues17 ++ clues18 ++ clues19 ++ clues20 ++ clues21 ++ clues22 ++ clues23) ++ (clues24 ++ clues25 ++ clues26 ++ clues27 ++ clues28 ++ clues29 ++ clues30 ++ clues31 ++ clues32 ++ clues33)) := by
  refine ⟨groupOK,?_⟩
  rw [menu,if_neg (by decide),if_neg (by decide),if_pos (by decide)]
  unfold options
  rw [leftOK0,rightOK0,leftOK1,rightOK1]
  exact joinGrid (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together piece0 piece1) piece2) piece3) piece4) piece5) piece6) piece7) piece8) piece9) piece10) piece11) piece12) piece13) piece14) piece15) piece16) piece17) piece18) piece19) piece20) piece21) piece22) piece23) (together (together (together (together (together (together (together (together (together piece24 piece25) piece26) piece27) piece28) piece29) piece30) piece31) piece32) piece33)

theorem route8201 : RoutedChart 8201 3 :=
  completeChart _ _ _ _ _ (by decide) pass8201 gridOK
#print axioms route8201
end Q6TwoAxis.Mid25.D8201
