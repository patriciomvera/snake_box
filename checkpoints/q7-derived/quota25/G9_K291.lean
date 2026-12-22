import G9_Start
namespace Q6TwoAxis.Mid25.D9
open Stabilizer Cert26.L.Pair25
set_option maxHeartbeats 90000000
set_option maxRecDepth 12000
def clues291 := refs25 18 2 0x21010101008100808080808
theorem piece291 : Segment leftIds iso9 (grid leftK291 rightK) clues291 := by decide +kernel
#print axioms piece291
end Q6TwoAxis.Mid25.D9
