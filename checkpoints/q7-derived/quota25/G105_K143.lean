import G105_Start
namespace Q6TwoAxis.Mid25.D105
open Stabilizer Cert26.L.Pair25
set_option maxHeartbeats 90000000
set_option maxRecDepth 12000
def clues143 := refs25 48 9 0x2626010000820989898980c006208000109000082000241400060806260606060605
theorem piece143 : Segment leftIds iso105 (grid leftK143 rightK) clues143 := by decide +kernel
#print axioms piece143
end Q6TwoAxis.Mid25.D105
