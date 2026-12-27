import G9_Start
namespace Q6TwoAxis.Mid25.D9
open Stabilizer Cert26.L.Pair25
set_option maxHeartbeats 90000000
set_option maxRecDepth 12000
def clues496 := refs25 18 1 0x2c2c2c2c2c2c2c2c2c14141414141414141411
theorem piece496 : Segment leftIds iso9 (grid leftK496 rightK) clues496 := by decide +kernel
#print axioms piece496
end Q6TwoAxis.Mid25.D9
