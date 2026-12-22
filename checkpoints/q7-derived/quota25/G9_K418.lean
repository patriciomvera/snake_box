import G9_Start
namespace Q6TwoAxis.Mid25.D9
open Stabilizer Cert26.L.Pair25
set_option maxHeartbeats 90000000
set_option maxRecDepth 12000
def clues418 := refs25 18 1 0x2e2e2e2e2e2e2e2e2e14141414141414141411
theorem piece418 : Segment leftIds iso9 (grid leftK418 rightK) clues418 := by decide +kernel
#print axioms piece418
end Q6TwoAxis.Mid25.D9
