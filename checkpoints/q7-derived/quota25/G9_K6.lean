import G9_Start
namespace Q6TwoAxis.Mid25.D9
open Stabilizer Cert26.L.Pair25
set_option maxHeartbeats 90000000
set_option maxRecDepth 12000
def clues6 := refs25 18 2 0x208040218021e02041802020202020c
theorem piece6 : Segment leftIds iso9 (grid leftK6 rightK) clues6 := by decide +kernel
#print axioms piece6
end Q6TwoAxis.Mid25.D9
