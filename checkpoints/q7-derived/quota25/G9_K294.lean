import G9_Start
namespace Q6TwoAxis.Mid25.D9
open Stabilizer Cert26.L.Pair25
set_option maxHeartbeats 90000000
set_option maxRecDepth 12000
def clues294 := refs25 18 1 0x2e2a2e2a2e2a2e2a2a1414142a142a142a1411
theorem piece294 : Segment leftIds iso9 (grid leftK294 rightK) clues294 := by decide +kernel
#print axioms piece294
end Q6TwoAxis.Mid25.D9
