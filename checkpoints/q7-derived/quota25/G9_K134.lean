import G9_Start
namespace Q6TwoAxis.Mid25.D9
open Stabilizer Cert26.L.Pair25
set_option maxHeartbeats 90000000
set_option maxRecDepth 12000
def clues134 := refs25 18 2 0x21004041e041e1e04040408
theorem piece134 : Segment leftIds iso9 (grid leftK134 rightK) clues134 := by decide +kernel
#print axioms piece134
end Q6TwoAxis.Mid25.D9
