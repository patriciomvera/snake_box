import G9_Start
namespace Q6TwoAxis.Mid25.D9
open Stabilizer Cert26.L.Pair25
set_option maxHeartbeats 90000000
set_option maxRecDepth 12000
def clues109 := refs25 18 2 0x2100404041a1a1a04040408
theorem piece109 : Segment leftIds iso9 (grid leftK109 rightK) clues109 := by decide +kernel
#print axioms piece109
end Q6TwoAxis.Mid25.D9
