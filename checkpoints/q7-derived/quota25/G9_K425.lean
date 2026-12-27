import G9_Start
namespace Q6TwoAxis.Mid25.D9
open Stabilizer Cert26.L.Pair25
set_option maxHeartbeats 90000000
set_option maxRecDepth 12000
def clues425 := refs25 18 3 0x41c0002082c2c2c2c2c04
theorem piece425 : Segment leftIds iso9 (grid leftK425 rightK) clues425 := by decide +kernel
#print axioms piece425
end Q6TwoAxis.Mid25.D9
