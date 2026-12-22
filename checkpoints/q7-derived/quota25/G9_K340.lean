import G9_Start
namespace Q6TwoAxis.Mid25.D9
open Stabilizer Cert26.L.Pair25
set_option maxHeartbeats 90000000
set_option maxRecDepth 12000
def clues340 := refs25 18 1 0x2e2828282e282e282814142828142814281411
theorem piece340 : Segment leftIds iso9 (grid leftK340 rightK) clues340 := by decide +kernel
#print axioms piece340
end Q6TwoAxis.Mid25.D9
