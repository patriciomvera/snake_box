import G9_Start
namespace Q6TwoAxis.Mid25.D9
open Stabilizer Cert26.L.Pair25
set_option maxHeartbeats 90000000
set_option maxRecDepth 12000
def clues166 := refs25 18 3 0x88888808080888081c000208020202020204
theorem piece166 : Segment leftIds iso9 (grid leftK166 rightK) clues166 := by decide +kernel
#print axioms piece166
end Q6TwoAxis.Mid25.D9
