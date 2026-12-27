import G9_Start
namespace Q6TwoAxis.Mid25.D9
open Stabilizer Cert26.L.Pair25
set_option maxHeartbeats 90000000
set_option maxRecDepth 12000
def clues410 := refs25 18 1 0x1414141414141414140e0e0e0e0e0e0e0e0e11
theorem piece410 : Segment leftIds iso9 (grid leftK410 rightK) clues410 := by decide +kernel
#print axioms piece410
end Q6TwoAxis.Mid25.D9
