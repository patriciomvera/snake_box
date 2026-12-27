import G9_Start
namespace Q6TwoAxis.Mid25.D9
open Stabilizer Cert26.L.Pair25
set_option maxHeartbeats 90000000
set_option maxRecDepth 12000
def clues310 := refs25 18 3 0x1c1400020814142e1414142e06
theorem piece310 : Segment leftIds iso9 (grid leftK310 rightK) clues310 := by decide +kernel
#print axioms piece310
end Q6TwoAxis.Mid25.D9
