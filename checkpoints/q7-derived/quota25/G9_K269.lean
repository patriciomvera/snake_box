import G9_Start
namespace Q6TwoAxis.Mid25.D9
open Stabilizer Cert26.L.Pair25
set_option maxHeartbeats 90000000
set_option maxRecDepth 12000
def clues269 := refs25 18 1 0x10101008100808080812121212121212121211
theorem piece269 : Segment leftIds iso9 (grid leftK269 rightK) clues269 := by decide +kernel
#print axioms piece269
end Q6TwoAxis.Mid25.D9
