import Check2415919113
import GridK0
import GridK1
import GridK2
import GridK3
import GridK4
import GridK5
import GridK6
import GridK7
import GridK8
import GridK9
namespace Q6TwoAxis.Mid25
open Stabilizer Cert26.L.Pair25
set_option maxHeartbeats 90000000
set_option maxRecDepth 12000
theorem gridOK : certified 2415919113 4 leftIds iso2415919113 (clues0 ++ clues1 ++ clues2 ++ clues3 ++ clues4 ++ clues5 ++ clues6 ++ clues7 ++ clues8 ++ clues9) := by
  refine ⟨groupOK,?_⟩
  have eq : menu 2415919113 4 = grid (leftK0 ++ leftK1 ++ leftK2 ++ leftK3 ++ leftK4 ++ leftK5 ++ leftK6 ++ leftK7 ++ leftK8 ++ leftK9) rightK := by
    rw [menu,if_neg (by decide),if_neg (by decide),if_neg (by decide),options,leftOK,rightOK]
    rfl
  rw [eq]
  exact (together (together (together (together (together (together (together (together (together piece0 piece1) piece2) piece3) piece4) piece5) piece6) piece7) piece8) piece9)

theorem route2415919113 : RoutedChart 2415919113 4 :=
  completeChart _ _ _ _ _ (by decide) pass2415919113 gridOK
#print axioms route2415919113
end Q6TwoAxis.Mid25
