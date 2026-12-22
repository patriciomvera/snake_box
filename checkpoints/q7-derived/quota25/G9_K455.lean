import G9_Start
namespace Q6TwoAxis.Mid25.D9
open Stabilizer Cert26.L.Pair25
set_option maxHeartbeats 90000000
set_option maxRecDepth 12000
def clues455 := refs25 18 1 0xc0c0c0606060606060e1616160e0e0e160e11
theorem piece455 : Segment leftIds iso9 (grid leftK455 rightK) clues455 := by decide +kernel
#print axioms piece455
end Q6TwoAxis.Mid25.D9
