import G9_Start
namespace Q6TwoAxis.Mid25.D9
open Stabilizer Cert26.L.Pair25
set_option maxHeartbeats 90000000
set_option maxRecDepth 12000
def clues83 := refs25 18 2 0x21004041e041e1e04040408
theorem piece83 : Segment leftIds iso9 (grid leftK83 rightK) clues83 := by decide +kernel
#print axioms piece83
end Q6TwoAxis.Mid25.D9
