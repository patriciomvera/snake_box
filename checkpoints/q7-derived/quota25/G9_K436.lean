import G9_Start
namespace Q6TwoAxis.Mid25.D9
open Stabilizer Cert26.L.Pair25
set_option maxHeartbeats 90000000
set_option maxRecDepth 12000
def clues436 := refs25 18 1 0x10101008100808080828282828282828282811
theorem piece436 : Segment leftIds iso9 (grid leftK436 rightK) clues436 := by decide +kernel
#print axioms piece436
end Q6TwoAxis.Mid25.D9
