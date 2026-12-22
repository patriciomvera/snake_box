import C32790_0
import C32790_1
import C32790_2
import C32790_3
import C32790_4
import C32790_5
import C32790_6
import C32790_7
import C32790_8
import C32790_9
import C32790_10
import C32790_11
import C32790_12
import C32790_13
import C32790_14
import C32790_15
import C32790_16
import C32790_17
import C32790_18
import C32790_19
import C32790_20
import C32790_21
import C32790_22
import C32790_23
import C32790_24
import C32790_25
namespace Q6TwoAxis.Mid25
open Cert26.L.Pair25
set_option maxRecDepth 30000
set_option maxHeartbeats 120000000
private theorem joinRows32790 {l r : List Item}
    (a : l.all (routeTest 32790)) (b : r.all (routeTest 32790)) :
    (l ++ r).all (routeTest 32790) := by
  rw [List.all_append, a, b]
  rfl

theorem pass32790 : rows32790.all (routeTest 32790) :=
  (joinRows32790 (joinRows32790 (joinRows32790 (joinRows32790 (joinRows32790 (joinRows32790 (joinRows32790 (joinRows32790 (joinRows32790 (joinRows32790 (joinRows32790 (joinRows32790 (joinRows32790 (joinRows32790 (joinRows32790 (joinRows32790 (joinRows32790 (joinRows32790 (joinRows32790 (joinRows32790 (joinRows32790 (joinRows32790 (joinRows32790 (joinRows32790 (joinRows32790 ok32790_0 ok32790_1) ok32790_2) ok32790_3) ok32790_4) ok32790_5) ok32790_6) ok32790_7) ok32790_8) ok32790_9) ok32790_10) ok32790_11) ok32790_12) ok32790_13) ok32790_14) ok32790_15) ok32790_16) ok32790_17) ok32790_18) ok32790_19) ok32790_20) ok32790_21) ok32790_22) ok32790_23) ok32790_24) ok32790_25)
#print axioms pass32790
end Q6TwoAxis.Mid25
