import G9_Start
namespace Q6TwoAxis.Mid25.D9
open Stabilizer Cert26.L.Pair25
set_option maxHeartbeats 90000000
set_option maxRecDepth 12000
def clues194 := refs25 18 1 0x2020202020202020218181818181818181811
theorem piece194 : Segment leftIds iso9 (grid leftK194 rightK) clues194 := by decide +kernel
#print axioms piece194
end Q6TwoAxis.Mid25.D9
