import G9_Start
namespace Q6TwoAxis.Mid25.D9
open Stabilizer Cert26.L.Pair25
set_option maxHeartbeats 90000000
set_option maxRecDepth 12000
def clues169 := refs25 18 3 0x41c000208222222222204
theorem piece169 : Segment leftIds iso9 (grid leftK169 rightK) clues169 := by decide +kernel
#print axioms piece169
end Q6TwoAxis.Mid25.D9
