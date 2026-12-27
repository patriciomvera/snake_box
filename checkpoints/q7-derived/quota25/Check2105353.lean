import C2105353_0
import C2105353_1
import C2105353_2
import C2105353_3
import C2105353_4
import C2105353_5
import C2105353_6
import C2105353_7
import C2105353_8
import C2105353_9
import C2105353_10
import C2105353_11
import C2105353_12
import C2105353_13
import C2105353_14
import C2105353_15
import C2105353_16
import C2105353_17
import C2105353_18
import C2105353_19
namespace Q6TwoAxis.Mid25
open Cert26.L.Pair25
set_option maxRecDepth 30000
set_option maxHeartbeats 120000000
private theorem joinRows2105353 {l r : List Item}
    (a : l.all (routeTest 2105353)) (b : r.all (routeTest 2105353)) :
    (l ++ r).all (routeTest 2105353) := by
  rw [List.all_append, a, b]
  rfl

theorem pass2105353 : rows2105353.all (routeTest 2105353) :=
  (joinRows2105353 (joinRows2105353 (joinRows2105353 (joinRows2105353 (joinRows2105353 (joinRows2105353 (joinRows2105353 (joinRows2105353 (joinRows2105353 (joinRows2105353 (joinRows2105353 (joinRows2105353 (joinRows2105353 (joinRows2105353 (joinRows2105353 (joinRows2105353 (joinRows2105353 (joinRows2105353 (joinRows2105353 ok2105353_0 ok2105353_1) ok2105353_2) ok2105353_3) ok2105353_4) ok2105353_5) ok2105353_6) ok2105353_7) ok2105353_8) ok2105353_9) ok2105353_10) ok2105353_11) ok2105353_12) ok2105353_13) ok2105353_14) ok2105353_15) ok2105353_16) ok2105353_17) ok2105353_18) ok2105353_19)
#print axioms pass2105353
end Q6TwoAxis.Mid25
