import G9_Start
namespace Q6TwoAxis.Mid25.D9
open Stabilizer Cert26.L.Pair25
set_option maxHeartbeats 90000000
set_option maxRecDepth 12000
def clues384 := refs25 18 3 0x5848480800020c161216121612161207
theorem piece384 : Segment leftIds iso9 (grid leftK384 rightK) clues384 := by decide +kernel
#print axioms piece384
end Q6TwoAxis.Mid25.D9
