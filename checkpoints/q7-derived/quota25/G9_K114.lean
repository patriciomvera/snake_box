import G9_Start
namespace Q6TwoAxis.Mid25.D9
open Stabilizer Cert26.L.Pair25
set_option maxHeartbeats 90000000
set_option maxRecDepth 12000
def clues114 := refs25 18 3 0x41c0002081a1a1a1a1a04
theorem piece114 : Segment leftIds iso9 (grid leftK114 rightK) clues114 := by decide +kernel
#print axioms piece114
end Q6TwoAxis.Mid25.D9
