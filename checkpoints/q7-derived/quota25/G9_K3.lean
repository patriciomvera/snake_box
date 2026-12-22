import G9_Start
namespace Q6TwoAxis.Mid25.D9
open Stabilizer Cert26.L.Pair25
set_option maxHeartbeats 90000000
set_option maxRecDepth 12000
def clues3 := refs25 18 1 0x1a1a1a1a1a1a1a1a1a11
theorem piece3 : Segment leftIds iso9 (grid leftK3 rightK) clues3 := by decide +kernel
#print axioms piece3
end Q6TwoAxis.Mid25.D9
