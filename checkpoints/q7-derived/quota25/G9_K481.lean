import G9_Start
namespace Q6TwoAxis.Mid25.D9
open Stabilizer Cert26.L.Pair25
set_option maxHeartbeats 90000000
set_option maxRecDepth 12000
def clues481 := refs25 18 3 0x1c1400020814142e1414142e06
theorem piece481 : Segment leftIds iso9 (grid leftK481 rightK) clues481 := by decide +kernel
#print axioms piece481
end Q6TwoAxis.Mid25.D9
