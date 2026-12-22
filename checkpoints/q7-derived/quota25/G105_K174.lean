import G105_Start
namespace Q6TwoAxis.Mid25.D105
open Stabilizer Cert26.L.Pair25
set_option maxHeartbeats 90000000
set_option maxRecDepth 12000
def clues174 := refs25 48 3 0x13130040002084444445c5c5c5c5c44444444524a4a4a4a4a4a4a525252524a5c4a4a4a5c4a4a4a5c4a4a4c4c4c4c4c28
theorem piece174 : Segment leftIds iso105 (grid leftK174 rightK) clues174 := by decide +kernel
#print axioms piece174
end Q6TwoAxis.Mid25.D105
