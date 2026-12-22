import G9_Start
namespace Q6TwoAxis.Mid25.D9
open Stabilizer Cert26.L.Pair25
set_option maxHeartbeats 90000000
set_option maxRecDepth 12000
def clues196 := refs25 18 3 0x1c140002080202180202021806
theorem piece196 : Segment leftIds iso9 (grid leftK196 rightK) clues196 := by decide +kernel
#print axioms piece196
end Q6TwoAxis.Mid25.D9
