import G9_Start
namespace Q6TwoAxis.Mid25.D9
open Stabilizer Cert26.L.Pair25
set_option maxHeartbeats 90000000
set_option maxRecDepth 12000
def clues308 := refs25 18 1 0x1414141414141414142e2e2e2e2e2e2e2e2e11
theorem piece308 : Segment leftIds iso9 (grid leftK308 rightK) clues308 := by decide +kernel
#print axioms piece308
end Q6TwoAxis.Mid25.D9
