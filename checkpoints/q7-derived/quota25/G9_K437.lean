import G9_Start
namespace Q6TwoAxis.Mid25.D9
open Stabilizer Cert26.L.Pair25
set_option maxHeartbeats 90000000
set_option maxRecDepth 12000
def clues437 := refs25 18 1 0xc0c0c0c0c0c0c0c0c12120808080808120811
theorem piece437 : Segment leftIds iso9 (grid leftK437 rightK) clues437 := by decide +kernel
#print axioms piece437
end Q6TwoAxis.Mid25.D9
