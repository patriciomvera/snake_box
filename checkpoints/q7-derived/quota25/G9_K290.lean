import G9_Start
namespace Q6TwoAxis.Mid25.D9
open Stabilizer Cert26.L.Pair25
set_option maxHeartbeats 90000000
set_option maxRecDepth 12000
def clues290 := refs25 18 1 0x10101010101010101008080808080808080811
theorem piece290 : Segment leftIds iso9 (grid leftK290 rightK) clues290 := by decide +kernel
#print axioms piece290
end Q6TwoAxis.Mid25.D9
