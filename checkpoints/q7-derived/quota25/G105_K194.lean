import G105_Start
namespace Q6TwoAxis.Mid25.D105
open Stabilizer Cert26.L.Pair25
set_option maxHeartbeats 90000000
set_option maxRecDepth 12000
def clues194 := refs25 48 5 0x2e00000182038b83838383814000a0a4e4e4e584e4e4e584e4e4e585e4848485e4848485e4848484858484848581d
theorem piece194 : Segment leftIds iso105 (grid leftK194 rightK) clues194 := by decide +kernel
#print axioms piece194
end Q6TwoAxis.Mid25.D105
