import G9_Start
namespace Q6TwoAxis.Mid25.D9
open Stabilizer Cert26.L.Pair25
set_option maxHeartbeats 90000000
set_option maxRecDepth 12000
def clues438 := refs25 18 1 0x1414141414141414140e0e0e0e0e0e0e0e0e11
theorem piece438 : Segment leftIds iso9 (grid leftK438 rightK) clues438 := by decide +kernel
#print axioms piece438
end Q6TwoAxis.Mid25.D9
