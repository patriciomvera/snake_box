import G9_Start
namespace Q6TwoAxis.Mid25.D9
open Stabilizer Cert26.L.Pair25
set_option maxHeartbeats 90000000
set_option maxRecDepth 12000
def clues460 := refs25 18 1 0x16121612161216121204020202020204040211
theorem piece460 : Segment leftIds iso9 (grid leftK460 rightK) clues460 := by decide +kernel
#print axioms piece460
end Q6TwoAxis.Mid25.D9
