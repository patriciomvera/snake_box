import G105_Start
namespace Q6TwoAxis.Mid25.D105
open Stabilizer Cert26.L.Pair25
set_option maxHeartbeats 90000000
set_option maxRecDepth 12000
def clues119 := refs25 48 7 0x41c00020e1a1a1a0a0a0a1a0a0a0a090000820a06868686868140006080a280a0a0a0a05
theorem piece119 : Segment leftIds iso105 (grid leftK119 rightK) clues119 := by decide +kernel
#print axioms piece119
end Q6TwoAxis.Mid25.D105
