import G9_Start
namespace Q6TwoAxis.Mid25.D9
open Stabilizer Cert26.L.Pair25
set_option maxHeartbeats 90000000
set_option maxRecDepth 12000
def clues415 := refs25 18 1 0x262e2e2e2626262e2614141414141414141411
theorem piece415 : Segment leftIds iso9 (grid leftK415 rightK) clues415 := by decide +kernel
#print axioms piece415
end Q6TwoAxis.Mid25.D9
