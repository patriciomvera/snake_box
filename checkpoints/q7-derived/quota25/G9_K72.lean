import G9_Start
namespace Q6TwoAxis.Mid25.D9
open Stabilizer Cert26.L.Pair25
set_option maxHeartbeats 90000000
set_option maxRecDepth 12000
def clues72 := refs25 18 1 0x2c2c2c2c2c2c2c2c2c0c0c26040c1e04040411
theorem piece72 : Segment leftIds iso9 (grid leftK72 rightK) clues72 := by decide +kernel
#print axioms piece72
end Q6TwoAxis.Mid25.D9
