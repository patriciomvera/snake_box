import G9_Start
namespace Q6TwoAxis.Mid25.D9
open Stabilizer Cert26.L.Pair25
set_option maxHeartbeats 90000000
set_option maxRecDepth 12000
def clues378 := refs25 18 1 0x2c2c2c2c2c2c2c2c2c162c16162c2c16161611
theorem piece378 : Segment leftIds iso9 (grid leftK378 rightK) clues378 := by decide +kernel
#print axioms piece378
end Q6TwoAxis.Mid25.D9
