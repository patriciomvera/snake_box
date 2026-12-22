import C129_0
import C129_1
import C129_2
import C129_3
import C129_4
import C129_5
import C129_6
import C129_7
import C129_8
import C129_9
import C129_10
import C129_11
import C129_12
import C129_13
import C129_14
import C129_15
import C129_16
import C129_17
import C129_18
import C129_19
import C129_20
import C129_21
import C129_22
import C129_23
import C129_24
import C129_25
import C129_26
import C129_27
import C129_28
import C129_29
import C129_30
import C129_31
import C129_32
import C129_33
import C129_34
namespace Q6TwoAxis.Mid25
open Cert26.L.Pair25
set_option maxRecDepth 30000
set_option maxHeartbeats 120000000
private theorem joinRows129 {l r : List Item}
    (a : l.all (routeTest 129)) (b : r.all (routeTest 129)) :
    (l ++ r).all (routeTest 129) := by
  rw [List.all_append, a, b]
  rfl

theorem pass129 : rows129.all (routeTest 129) :=
  (joinRows129 (joinRows129 (joinRows129 (joinRows129 (joinRows129 (joinRows129 (joinRows129 (joinRows129 (joinRows129 (joinRows129 (joinRows129 (joinRows129 (joinRows129 (joinRows129 (joinRows129 (joinRows129 (joinRows129 (joinRows129 (joinRows129 (joinRows129 (joinRows129 (joinRows129 (joinRows129 (joinRows129 (joinRows129 (joinRows129 (joinRows129 (joinRows129 (joinRows129 (joinRows129 (joinRows129 (joinRows129 (joinRows129 (joinRows129 ok129_0 ok129_1) ok129_2) ok129_3) ok129_4) ok129_5) ok129_6) ok129_7) ok129_8) ok129_9) ok129_10) ok129_11) ok129_12) ok129_13) ok129_14) ok129_15) ok129_16) ok129_17) ok129_18) ok129_19) ok129_20) ok129_21) ok129_22) ok129_23) ok129_24) ok129_25) ok129_26) ok129_27) ok129_28) ok129_29) ok129_30) ok129_31) ok129_32) ok129_33) ok129_34)
#print axioms pass129
end Q6TwoAxis.Mid25
