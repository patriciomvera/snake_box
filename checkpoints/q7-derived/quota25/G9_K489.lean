import G9_Start
namespace Q6TwoAxis.Mid25.D9
open Stabilizer Cert26.L.Pair25
set_option maxHeartbeats 90000000
set_option maxRecDepth 12000
def clues489 := refs25 18 1 0xe1616160e0e0e160e0e2c0e2c2c0e0e0e0e11
theorem piece489 : Segment leftIds iso9 (grid leftK489 rightK) clues489 := by decide +kernel
#print axioms piece489
end Q6TwoAxis.Mid25.D9
