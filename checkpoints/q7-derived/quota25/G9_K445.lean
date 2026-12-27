import G9_Start
namespace Q6TwoAxis.Mid25.D9
open Stabilizer Cert26.L.Pair25
set_option maxHeartbeats 90000000
set_option maxRecDepth 12000
def clues445 := refs25 18 1 0x1414141414141414142e2e2e2e2e2e2e2e2e11
theorem piece445 : Segment leftIds iso9 (grid leftK445 rightK) clues445 := by decide +kernel
#print axioms piece445
end Q6TwoAxis.Mid25.D9
