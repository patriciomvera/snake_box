import G105_Start
namespace Q6TwoAxis.Mid25.D105
open Stabilizer Cert26.L.Pair25
set_option maxHeartbeats 90000000
set_option maxRecDepth 12000
def clues2 := refs25 48 4 0x818080818080808180808080000100010000000100000000b800041c00020e001000000010000007
theorem piece2 : Segment leftIds iso105 (grid leftK2 rightK) clues2 := by decide +kernel
#print axioms piece2
end Q6TwoAxis.Mid25.D105
