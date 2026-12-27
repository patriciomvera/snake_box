import G105_Start
namespace Q6TwoAxis.Mid25.D105
open Stabilizer Cert26.L.Pair25
set_option maxHeartbeats 90000000
set_option maxRecDepth 12000
def clues155 := refs25 48 7 0x7070040002081c1c1c1c1c0400008200004240002084c4c4c5c4c4c4c5c4c4c4c5c5c5c5c5c0f
theorem piece155 : Segment leftIds iso105 (grid leftK155 rightK) clues155 := by decide +kernel
#print axioms piece155
end Q6TwoAxis.Mid25.D105
