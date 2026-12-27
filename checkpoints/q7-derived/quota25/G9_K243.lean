import G9_Start
namespace Q6TwoAxis.Mid25.D9
open Stabilizer Cert26.L.Pair25
set_option maxHeartbeats 90000000
set_option maxRecDepth 12000
def clues243 := refs25 18 1 0x606060606060606061c1c1c1c1c1c1c1c1c11
theorem piece243 : Segment leftIds iso9 (grid leftK243 rightK) clues243 := by decide +kernel
#print axioms piece243
end Q6TwoAxis.Mid25.D9
