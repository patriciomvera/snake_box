import G105_Start
namespace Q6TwoAxis.Mid25.D105
open Stabilizer Cert26.L.Pair25
set_option maxHeartbeats 90000000
set_option maxRecDepth 12000
def clues151 := refs25 48 7 0x2020e868686868e8686868e868683400060808080808280828060000820a0a0202020202018000208282828282804
theorem piece151 : Segment leftIds iso105 (grid leftK151 rightK) clues151 := by decide +kernel
#print axioms piece151
end Q6TwoAxis.Mid25.D105
