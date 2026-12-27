import G9_Start
namespace Q6TwoAxis.Mid25.D9
open Stabilizer Cert26.L.Pair25
set_option maxHeartbeats 90000000
set_option maxRecDepth 12000
def clues133 := refs25 18 1 0x1e1e1e1e1e1e1e1e1e04040404040404040411
theorem piece133 : Segment leftIds iso9 (grid leftK133 rightK) clues133 := by decide +kernel
#print axioms piece133
end Q6TwoAxis.Mid25.D9
