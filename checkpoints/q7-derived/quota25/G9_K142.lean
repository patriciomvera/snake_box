import G9_Start
namespace Q6TwoAxis.Mid25.D9
open Stabilizer Cert26.L.Pair25
set_option maxHeartbeats 90000000
set_option maxRecDepth 12000
def clues142 := refs25 18 1 0x1e1a1e1a1e1a1e1a1a04040000040004000011
theorem piece142 : Segment leftIds iso9 (grid leftK142 rightK) clues142 := by decide +kernel
#print axioms piece142
end Q6TwoAxis.Mid25.D9
