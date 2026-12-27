import G9_Start
namespace Q6TwoAxis.Mid25.D9
open Stabilizer Cert26.L.Pair25
set_option maxHeartbeats 90000000
set_option maxRecDepth 12000
def clues389 := refs25 18 3 0x41c000208121212121204
theorem piece389 : Segment leftIds iso9 (grid leftK389 rightK) clues389 := by decide +kernel
#print axioms piece389
end Q6TwoAxis.Mid25.D9
