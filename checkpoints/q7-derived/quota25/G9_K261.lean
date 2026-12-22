import G9_Start
namespace Q6TwoAxis.Mid25.D9
open Stabilizer Cert26.L.Pair25
set_option maxHeartbeats 90000000
set_option maxRecDepth 12000
def clues261 := refs25 18 1 0x1412101014101612100a0a0a0a0a0a0a0a0a11
theorem piece261 : Segment leftIds iso9 (grid leftK261 rightK) clues261 := by decide +kernel
#print axioms piece261
end Q6TwoAxis.Mid25.D9
