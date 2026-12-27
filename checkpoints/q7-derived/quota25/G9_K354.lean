import G9_Start
namespace Q6TwoAxis.Mid25.D9
open Stabilizer Cert26.L.Pair25
set_option maxHeartbeats 90000000
set_option maxRecDepth 12000
def clues354 := refs25 18 1 0x2e122e122e122e121214121212141214121211
theorem piece354 : Segment leftIds iso9 (grid leftK354 rightK) clues354 := by decide +kernel
#print axioms piece354
end Q6TwoAxis.Mid25.D9
