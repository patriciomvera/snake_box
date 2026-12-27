import G9_Start
namespace Q6TwoAxis.Mid25.D9
open Stabilizer Cert26.L.Pair25
set_option maxHeartbeats 90000000
set_option maxRecDepth 12000
def clues422 := refs25 18 1 0x2c2c2c2c2c2c2c2c2c24242424242424242411
theorem piece422 : Segment leftIds iso9 (grid leftK422 rightK) clues422 := by decide +kernel
#print axioms piece422
end Q6TwoAxis.Mid25.D9
