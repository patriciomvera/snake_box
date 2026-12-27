import G9_Start
namespace Q6TwoAxis.Mid25.D9
open Stabilizer Cert26.L.Pair25
set_option maxHeartbeats 90000000
set_option maxRecDepth 12000
def clues50 := refs25 18 1 0x1a1a1a1a1a1a1a1a1a00000000000000000011
theorem piece50 : Segment leftIds iso9 (grid leftK50 rightK) clues50 := by decide +kernel
#print axioms piece50
end Q6TwoAxis.Mid25.D9
