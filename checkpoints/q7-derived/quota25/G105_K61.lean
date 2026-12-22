import G105_Start
namespace Q6TwoAxis.Mid25.D105
open Stabilizer Cert26.L.Pair25
set_option maxHeartbeats 90000000
set_option maxRecDepth 12000
def clues61 := refs25 48 7 0x4100002120001042a2a2a2a01800041c00020e444444544444445407
theorem piece61 : Segment leftIds iso105 (grid leftK61 rightK) clues61 := by decide +kernel
#print axioms piece61
end Q6TwoAxis.Mid25.D105
