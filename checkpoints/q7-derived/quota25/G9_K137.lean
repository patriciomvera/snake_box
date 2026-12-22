import G9_Start
namespace Q6TwoAxis.Mid25.D9
open Stabilizer Cert26.L.Pair25
set_option maxHeartbeats 90000000
set_option maxRecDepth 12000
def clues137 := refs25 18 3 0x41c000208040404040404
theorem piece137 : Segment leftIds iso9 (grid leftK137 rightK) clues137 := by decide +kernel
#print axioms piece137
end Q6TwoAxis.Mid25.D9
