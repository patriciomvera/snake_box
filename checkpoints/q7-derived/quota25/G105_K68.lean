import G105_Start
namespace Q6TwoAxis.Mid25.D105
open Stabilizer Cert26.L.Pair25
set_option maxHeartbeats 90000000
set_option maxRecDepth 12000
def clues68 := refs25 48 6 0x54545454060001090000820f0f0a82020202020a8202020a820a8a8a8a8a8480002083c3c3c3c3c04
theorem piece68 : Segment leftIds iso105 (grid leftK68 rightK) clues68 := by decide +kernel
#print axioms piece68
end Q6TwoAxis.Mid25.D105
