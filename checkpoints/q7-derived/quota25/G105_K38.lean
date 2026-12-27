import G105_Start
namespace Q6TwoAxis.Mid25.D105
open Stabilizer Cert26.L.Pair25
set_option maxHeartbeats 90000000
set_option maxRecDepth 12000
def clues38 := refs25 48 5 0x10500008202040202020202020404040404030000a081030101038181818301010101c1c1c3c1c1c3c12
theorem piece38 : Segment leftIds iso105 (grid leftK38 rightK) clues38 := by decide +kernel
#print axioms piece38
end Q6TwoAxis.Mid25.D105
