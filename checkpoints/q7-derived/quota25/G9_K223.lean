import G9_Start
namespace Q6TwoAxis.Mid25.D9
open Stabilizer Cert26.L.Pair25
set_option maxHeartbeats 90000000
set_option maxRecDepth 12000
def clues223 := refs25 18 3 0x41c000208020202020204
theorem piece223 : Segment leftIds iso9 (grid leftK223 rightK) clues223 := by decide +kernel
#print axioms piece223
end Q6TwoAxis.Mid25.D9
