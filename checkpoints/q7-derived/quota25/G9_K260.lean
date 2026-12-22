import G9_Start
namespace Q6TwoAxis.Mid25.D9
open Stabilizer Cert26.L.Pair25
set_option maxHeartbeats 90000000
set_option maxRecDepth 12000
def clues260 := refs25 18 1 0x2222222222222222221212120a0a0a120a0a11
theorem piece260 : Segment leftIds iso9 (grid leftK260 rightK) clues260 := by decide +kernel
#print axioms piece260
end Q6TwoAxis.Mid25.D9
