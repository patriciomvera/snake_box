import G9_Start
namespace Q6TwoAxis.Mid25.D9
open Stabilizer Cert26.L.Pair25
set_option maxHeartbeats 90000000
set_option maxRecDepth 12000
def clues494 := refs25 18 1 0x26262626262626262624242424242424242411
theorem piece494 : Segment leftIds iso9 (grid leftK494 rightK) clues494 := by decide +kernel
#print axioms piece494
end Q6TwoAxis.Mid25.D9
