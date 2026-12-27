import G9_Start
namespace Q6TwoAxis.Mid25.D9
open Stabilizer Cert26.L.Pair25
set_option maxHeartbeats 90000000
set_option maxRecDepth 12000
def clues429 := refs25 18 1 0x1414101014101410101c1c1c1c1c1c1c1c1c11
theorem piece429 : Segment leftIds iso9 (grid leftK429 rightK) clues429 := by decide +kernel
#print axioms piece429
end Q6TwoAxis.Mid25.D9
