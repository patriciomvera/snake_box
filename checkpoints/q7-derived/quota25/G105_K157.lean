import G105_Start
namespace Q6TwoAxis.Mid25.D105
open Stabilizer Cert26.L.Pair25
set_option maxHeartbeats 90000000
set_option maxRecDepth 12000
def clues157 := refs25 48 5 0x141414301830181818181818303030300f00008213938505050f0f0f0f0f0505050505050c0400002084e4e4e4e4e04
theorem piece157 : Segment leftIds iso105 (grid leftK157 rightK) clues157 := by decide +kernel
#print axioms piece157
end Q6TwoAxis.Mid25.D105
