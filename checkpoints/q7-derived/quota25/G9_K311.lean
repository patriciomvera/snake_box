import G9_Start
namespace Q6TwoAxis.Mid25.D9
open Stabilizer Cert26.L.Pair25
set_option maxHeartbeats 90000000
set_option maxRecDepth 12000
def clues311 := refs25 18 1 0x2e2e2e2e2e2e2e2e2e14141414141414141411
theorem piece311 : Segment leftIds iso9 (grid leftK311 rightK) clues311 := by decide +kernel
#print axioms piece311
end Q6TwoAxis.Mid25.D9
