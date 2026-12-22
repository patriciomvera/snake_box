import G9_Start
namespace Q6TwoAxis.Mid25.D9
open Stabilizer Cert26.L.Pair25
set_option maxHeartbeats 90000000
set_option maxRecDepth 12000
def clues359 := refs25 18 3 0x41c000208121212121204
theorem piece359 : Segment leftIds iso9 (grid leftK359 rightK) clues359 := by decide +kernel
#print axioms piece359
end Q6TwoAxis.Mid25.D9
