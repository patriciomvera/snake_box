import G9_Start
namespace Q6TwoAxis.Mid25.D9
open Stabilizer Cert26.L.Pair25
set_option maxHeartbeats 90000000
set_option maxRecDepth 12000
def clues370 := refs25 18 1 0x14142e1414142e2e14162c16162c2c16161611
theorem piece370 : Segment leftIds iso9 (grid leftK370 rightK) clues370 := by decide +kernel
#print axioms piece370
end Q6TwoAxis.Mid25.D9
