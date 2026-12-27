import G9_Start
namespace Q6TwoAxis.Mid25.D9
open Stabilizer Cert26.L.Pair25
set_option maxHeartbeats 90000000
set_option maxRecDepth 12000
def clues224 := refs25 18 3 0x41c000208020202020204
theorem piece224 : Segment leftIds iso9 (grid leftK224 rightK) clues224 := by decide +kernel
#print axioms piece224
end Q6TwoAxis.Mid25.D9
