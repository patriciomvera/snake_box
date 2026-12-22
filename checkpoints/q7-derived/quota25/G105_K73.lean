import G105_Start
namespace Q6TwoAxis.Mid25.D105
open Stabilizer Cert26.L.Pair25
set_option maxHeartbeats 90000000
set_option maxRecDepth 12000
def clues73 := refs25 48 1 0x4e4e5e4e4e4e5e4e4e4e5e4e425442424a5c4a4a4254424234101010183c1818103410102200000008082a08000022002f
theorem piece73 : Segment leftIds iso105 (grid leftK73 rightK) clues73 := by decide +kernel
#print axioms piece73
end Q6TwoAxis.Mid25.D105
