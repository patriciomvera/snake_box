import G9_Start
namespace Q6TwoAxis.Mid25.D9
open Stabilizer Cert26.L.Pair25
set_option maxHeartbeats 90000000
set_option maxRecDepth 12000
def clues323 := refs25 18 1 0x2c2c2c2c2c2c2c2c2c10101010101010101011
theorem piece323 : Segment leftIds iso9 (grid leftK323 rightK) clues323 := by decide +kernel
#print axioms piece323
end Q6TwoAxis.Mid25.D9
