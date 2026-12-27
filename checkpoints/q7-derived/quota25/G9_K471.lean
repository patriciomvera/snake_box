import G9_Start
namespace Q6TwoAxis.Mid25.D9
open Stabilizer Cert26.L.Pair25
set_option maxHeartbeats 90000000
set_option maxRecDepth 12000
def clues471 := refs25 18 1 0x2e2e2e2e2e2e2e2e2e2c2c2c2c2c2c2c2c2c11
theorem piece471 : Segment leftIds iso9 (grid leftK471 rightK) clues471 := by decide +kernel
#print axioms piece471
end Q6TwoAxis.Mid25.D9
