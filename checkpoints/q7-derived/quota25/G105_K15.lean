import G105_Start
namespace Q6TwoAxis.Mid25.D105
open Stabilizer Cert26.L.Pair25
set_option maxHeartbeats 90000000
set_option maxRecDepth 12000
def clues15 := refs25 48 3 0xc8c848484848c8484848c848494909090949090909490909084808080848080808480808089000060832323252325205
theorem piece15 : Segment leftIds iso105 (grid leftK15 rightK) clues15 := by decide +kernel
#print axioms piece15
end Q6TwoAxis.Mid25.D105
