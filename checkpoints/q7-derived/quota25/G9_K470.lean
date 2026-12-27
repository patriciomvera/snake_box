import G9_Start
namespace Q6TwoAxis.Mid25.D9
open Stabilizer Cert26.L.Pair25
set_option maxHeartbeats 90000000
set_option maxRecDepth 12000
def clues470 := refs25 18 3 0x50585050505858501c000208141414141404
theorem piece470 : Segment leftIds iso9 (grid leftK470 rightK) clues470 := by decide +kernel
#print axioms piece470
end Q6TwoAxis.Mid25.D9
