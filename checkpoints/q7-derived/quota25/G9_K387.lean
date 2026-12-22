import G9_Start
namespace Q6TwoAxis.Mid25.D9
open Stabilizer Cert26.L.Pair25
set_option maxHeartbeats 90000000
set_option maxRecDepth 12000
def clues387 := refs25 18 1 0x2828282828282828281212280a0a20120a0a11
theorem piece387 : Segment leftIds iso9 (grid leftK387 rightK) clues387 := by decide +kernel
#print axioms piece387
end Q6TwoAxis.Mid25.D9
