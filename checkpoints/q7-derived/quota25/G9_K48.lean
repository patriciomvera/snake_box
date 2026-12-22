import G9_Start
namespace Q6TwoAxis.Mid25.D9
open Stabilizer Cert26.L.Pair25
set_option maxHeartbeats 90000000
set_option maxRecDepth 12000
def clues48 := refs25 18 1 0x2e2a2e2a2e2a2e2a2a14141010141014101011
theorem piece48 : Segment leftIds iso9 (grid leftK48 rightK) clues48 := by decide +kernel
#print axioms piece48
end Q6TwoAxis.Mid25.D9
