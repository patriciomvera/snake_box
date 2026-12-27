import G105_Start
namespace Q6TwoAxis.Mid25.D105
open Stabilizer Cert26.L.Pair25
set_option maxHeartbeats 90000000
set_option maxRecDepth 12000
def clues104 := refs25 48 6 0x20800010a00008584848482828282828282824000208121212121204
theorem piece104 : Segment leftIds iso105 (grid leftK104 rightK) clues104 := by decide +kernel
#print axioms piece104
end Q6TwoAxis.Mid25.D105
