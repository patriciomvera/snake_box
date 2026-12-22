import Map278
import Check278
namespace Q6TwoAxis.Mid25
open Cert26.L.Pair25
set_option maxRecDepth 30000
set_option maxHeartbeats 120000000
theorem route278 : RoutedChart 278 4 :=
  completeChart _ _ _ _ _ (by decide) pass278 cover278
#print axioms route278
end Q6TwoAxis.Mid25
