import Check16777238
import G16777238_K0
import G16777238_K1
import G16777238_K2
import G16777238_K3
import G16777238_K4
import G16777238_K5
import G16777238_K6
import G16777238_K7
import G16777238_K8
import G16777238_K9
import G16777238_K10
import G16777238_K11
import G16777238_K12
import G16777238_K13
import G16777238_K14
import G16777238_K15
import G16777238_K16
import G16777238_K17
import G16777238_K18
import G16777238_K19
import G16777238_K20
import G16777238_K21
import G16777238_K22
namespace Q6TwoAxis.Mid25.D16777238
open Stabilizer Cert26.L.Pair25
set_option maxHeartbeats 90000000
set_option maxRecDepth 12000
theorem gridOK : certified 16777238 4 leftIds iso16777238 (clues0 ++ clues1 ++ clues2 ++ clues3 ++ clues4 ++ clues5 ++ clues6 ++ clues7 ++ clues8 ++ clues9 ++ clues10 ++ clues11 ++ clues12 ++ clues13 ++ clues14 ++ clues15 ++ clues16 ++ clues17 ++ clues18 ++ clues19 ++ clues20 ++ clues21 ++ clues22) := by
  refine ⟨groupOK,?_⟩
  have eq : menu 16777238 4 = grid (leftK0 ++ leftK1 ++ leftK2 ++ leftK3 ++ leftK4 ++ leftK5 ++ leftK6 ++ leftK7 ++ leftK8 ++ leftK9 ++ leftK10 ++ leftK11 ++ leftK12 ++ leftK13 ++ leftK14 ++ leftK15 ++ leftK16 ++ leftK17 ++ leftK18 ++ leftK19 ++ leftK20 ++ leftK21 ++ leftK22) rightK := by
    rw [menu,if_neg (by decide),if_neg (by decide),if_neg (by decide),options,leftOK,rightOK]
    rfl
  rw [eq]
  exact (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together (together piece0 piece1) piece2) piece3) piece4) piece5) piece6) piece7) piece8) piece9) piece10) piece11) piece12) piece13) piece14) piece15) piece16) piece17) piece18) piece19) piece20) piece21) piece22)

theorem route16777238 : RoutedChart 16777238 4 :=
  completeChart _ _ _ _ _ (by decide) pass16777238 gridOK
#print axioms route16777238
end Q6TwoAxis.Mid25.D16777238
