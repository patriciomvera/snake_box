import G105_Start
namespace Q6TwoAxis.Mid25.D105
open Stabilizer Cert26.L.Pair25
set_option maxHeartbeats 90000000
set_option maxRecDepth 12000
def clues110 := refs25 48 1 0x161636161e1e1e3e16161636161616321e1e3a1e16163216321212121a3a1a1a12321212123612123e1a1a1a361212122f
theorem piece110 : Segment leftIds iso105 (grid leftK110 rightK) clues110 := by decide +kernel
#print axioms piece110
end Q6TwoAxis.Mid25.D105
