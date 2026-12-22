import G105_Start
namespace Q6TwoAxis.Mid25.D105
open Stabilizer Cert26.L.Pair25
set_option maxHeartbeats 90000000
set_option maxRecDepth 12000
def clues192 := refs25 48 5 0x4c5c4c4c4c5c4c4c4c5c090002829792860202020f0a82020f0a8213131693131316930500006083e5e3e3e3e3e05
theorem piece192 : Segment leftIds iso105 (grid leftK192 rightK) clues192 := by decide +kernel
#print axioms piece192
end Q6TwoAxis.Mid25.D105
