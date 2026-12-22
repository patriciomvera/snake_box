import G9_Start
namespace Q6TwoAxis.Mid25.D9
open Stabilizer Cert26.L.Pair25
set_option maxHeartbeats 90000000
set_option maxRecDepth 12000
def clues85 := refs25 18 1 0x1a1a1a1a1a1a1a1a1a00000000000000000011
theorem piece85 : Segment leftIds iso9 (grid leftK85 rightK) clues85 := by decide +kernel
#print axioms piece85
end Q6TwoAxis.Mid25.D9
