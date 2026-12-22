import G105_Start
namespace Q6TwoAxis.Mid25.D105
open Stabilizer Cert26.L.Pair25
set_option maxHeartbeats 90000000
set_option maxRecDepth 12000
def clues81 := refs25 48 3 0x707070d070707070d0d0d0d02c000a0a4c4c4c544c4c4c4c545454545a4242425a5a5a5a424242424254424242541d
theorem piece81 : Segment leftIds iso105 (grid leftK81 rightK) clues81 := by decide +kernel
#print axioms piece81
end Q6TwoAxis.Mid25.D105
