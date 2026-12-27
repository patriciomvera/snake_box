import G105_Start
namespace Q6TwoAxis.Mid25.D105
open Stabilizer Cert26.L.Pair25
set_option maxHeartbeats 90000000
set_option maxRecDepth 12000
def clues59 := refs25 48 7 0x41c00020e42424252424242060000820000424000208525252525204
theorem piece59 : Segment leftIds iso105 (grid leftK59 rightK) clues59 := by decide +kernel
#print axioms piece59
end Q6TwoAxis.Mid25.D105
