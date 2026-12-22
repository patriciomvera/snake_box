import G105_Start
namespace Q6TwoAxis.Mid25.D105
open Stabilizer Cert26.L.Pair25
set_option maxHeartbeats 90000000
set_option maxRecDepth 12000
def clues120 := refs25 48 7 0xa0a0a0a00c0002120001040505050514141414140400004240002080a0a0a0a0a04
theorem piece120 : Segment leftIds iso105 (grid leftK120 rightK) clues120 := by decide +kernel
#print axioms piece120
end Q6TwoAxis.Mid25.D105
