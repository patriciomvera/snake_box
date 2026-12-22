import G9_Start
namespace Q6TwoAxis.Mid25.D9
open Stabilizer Cert26.L.Pair25
set_option maxHeartbeats 90000000
set_option maxRecDepth 12000
def clues371 := refs25 18 1 0x2e2e2e2e2e2e2e2e2e14141414141414141411
theorem piece371 : Segment leftIds iso9 (grid leftK371 rightK) clues371 := by decide +kernel
#print axioms piece371
end Q6TwoAxis.Mid25.D9
