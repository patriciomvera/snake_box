import G105_Start
namespace Q6TwoAxis.Mid25.D105
open Stabilizer Cert26.L.Pair25
set_option maxHeartbeats 90000000
set_option maxRecDepth 12000
def clues136 := refs25 48 5 0x262404040404042404040424040c00018207070b03030303030b0303030b0301898181818184c0002081c1c1c1c1c04
theorem piece136 : Segment leftIds iso105 (grid leftK136 rightK) clues136 := by decide +kernel
#print axioms piece136
end Q6TwoAxis.Mid25.D105
