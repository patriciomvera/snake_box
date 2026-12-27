import G105_Start
namespace Q6TwoAxis.Mid25.D105
open Stabilizer Cert26.L.Pair25
set_option maxHeartbeats 90000000
set_option maxRecDepth 12000
def clues189 := refs25 48 3 0x170f0f0f0f0f170f0f0f170f02c000a084c4c4c5c4c4c4c5c4c4c4c5c0c0c0c1c0c0c0c1c0c0c0c1c1c1c1c3c1c1c3c1e
theorem piece189 : Segment leftIds iso105 (grid leftK189 rightK) clues189 := by decide +kernel
#print axioms piece189
end Q6TwoAxis.Mid25.D105
