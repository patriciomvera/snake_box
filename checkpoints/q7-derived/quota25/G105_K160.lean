import G105_Start
namespace Q6TwoAxis.Mid25.D105
open Stabilizer Cert26.L.Pair25
set_option maxHeartbeats 90000000
set_option maxRecDepth 12000
def clues160 := refs25 48 9 0x4e4e010000820f9393939393814002e161e000000820f8f87878f87878180002083e3e3e3e3e04
theorem piece160 : Segment leftIds iso105 (grid leftK160 rightK) clues160 := by decide +kernel
#print axioms piece160
end Q6TwoAxis.Mid25.D105
