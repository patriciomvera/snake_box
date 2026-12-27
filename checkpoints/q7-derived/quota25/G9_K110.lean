import G9_Start
namespace Q6TwoAxis.Mid25.D9
open Stabilizer Cert26.L.Pair25
set_option maxHeartbeats 90000000
set_option maxRecDepth 12000
def clues110 := refs25 18 3 0x7868680800020c1e1a1e1a1e1a1e1a07
theorem piece110 : Segment leftIds iso9 (grid leftK110 rightK) clues110 := by decide +kernel
#print axioms piece110
end Q6TwoAxis.Mid25.D9
