import G105_Start
namespace Q6TwoAxis.Mid25.D105
open Stabilizer Cert26.L.Pair25
set_option maxHeartbeats 90000000
set_option maxRecDepth 12000
def clues85 := refs25 48 9 0x3636010000820002c100002165600000182098d958d8d8d8d81800060806260606060605
theorem piece85 : Segment leftIds iso105 (grid leftK85 rightK) clues85 := by decide +kernel
#print axioms piece85
end Q6TwoAxis.Mid25.D105
