import G105_Start
namespace Q6TwoAxis.Mid25.D105
open Stabilizer Cert26.L.Pair25
set_option maxHeartbeats 90000000
set_option maxRecDepth 12000
def clues138 := refs25 48 7 0x13130040002080001082626262626020000410000208240404040404240404042404242424242410
theorem piece138 : Segment leftIds iso105 (grid leftK138 rightK) clues138 := by decide +kernel
#print axioms piece138
end Q6TwoAxis.Mid25.D105
