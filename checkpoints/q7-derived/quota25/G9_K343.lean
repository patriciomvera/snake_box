import G9_Start
namespace Q6TwoAxis.Mid25.D9
open Stabilizer Cert26.L.Pair25
set_option maxHeartbeats 90000000
set_option maxRecDepth 12000
def clues343 := refs25 18 1 0x1616162816281628162c2c28282c282c282811
theorem piece343 : Segment leftIds iso9 (grid leftK343 rightK) clues343 := by decide +kernel
#print axioms piece343
end Q6TwoAxis.Mid25.D9
