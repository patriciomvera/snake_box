import G9_Start
namespace Q6TwoAxis.Mid25.D9
open Stabilizer Cert26.L.Pair25
set_option maxHeartbeats 90000000
set_option maxRecDepth 12000
def clues216 := refs25 18 1 0x606060606060606060e0e0e0606060e060611
theorem piece216 : Segment leftIds iso9 (grid leftK216 rightK) clues216 := by decide +kernel
#print axioms piece216
end Q6TwoAxis.Mid25.D9
