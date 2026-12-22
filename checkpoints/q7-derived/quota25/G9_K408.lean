import G9_Start
namespace Q6TwoAxis.Mid25.D9
open Stabilizer Cert26.L.Pair25
set_option maxHeartbeats 90000000
set_option maxRecDepth 12000
def clues408 := refs25 18 1 0xa0a0a0a0a0a0a0a0a22222222222222222211
theorem piece408 : Segment leftIds iso9 (grid leftK408 rightK) clues408 := by decide +kernel
#print axioms piece408
end Q6TwoAxis.Mid25.D9
