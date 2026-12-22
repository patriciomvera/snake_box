import G9_Start
namespace Q6TwoAxis.Mid25.D9
open Stabilizer Cert26.L.Pair25
set_option maxHeartbeats 90000000
set_option maxRecDepth 12000
def clues112 := refs25 18 3 0x41c0002081a1a1a1a1a04
theorem piece112 : Segment leftIds iso9 (grid leftK112 rightK) clues112 := by decide +kernel
#print axioms piece112
end Q6TwoAxis.Mid25.D9
