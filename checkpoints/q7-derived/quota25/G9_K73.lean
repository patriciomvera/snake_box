import G9_Start
namespace Q6TwoAxis.Mid25.D9
open Stabilizer Cert26.L.Pair25
set_option maxHeartbeats 90000000
set_option maxRecDepth 12000
def clues73 := refs25 18 1 0x2c2c28282c282c282816161616161616161611
theorem piece73 : Segment leftIds iso9 (grid leftK73 rightK) clues73 := by decide +kernel
#print axioms piece73
end Q6TwoAxis.Mid25.D9
