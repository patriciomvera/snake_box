import G105_Start
namespace Q6TwoAxis.Mid25.D105
open Stabilizer Cert26.L.Pair25
set_option maxHeartbeats 90000000
set_option maxRecDepth 12000
def clues130 := refs25 48 3 0xf8f804000208564040405e48484856404040124002023e0a0a2836020220022002020a0a0a28020202203e3e3e3e3e28
theorem piece130 : Segment leftIds iso105 (grid leftK130 rightK) clues130 := by decide +kernel
#print axioms piece130
end Q6TwoAxis.Mid25.D105
