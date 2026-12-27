import G105_Start
namespace Q6TwoAxis.Mid25.D105
open Stabilizer Cert26.L.Pair25
set_option maxHeartbeats 90000000
set_option maxRecDepth 12000
def clues12 := refs25 48 7 0x48480400020832121212121205000182008c8c8c948c9481800060832020222124202021242020202020222022211
theorem piece12 : Segment leftIds iso105 (grid leftK12 rightK) clues12 := by decide +kernel
#print axioms piece12
end Q6TwoAxis.Mid25.D105
