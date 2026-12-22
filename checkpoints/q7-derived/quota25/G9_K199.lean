import G9_Start
namespace Q6TwoAxis.Mid25.D9
open Stabilizer Cert26.L.Pair25
set_option maxHeartbeats 90000000
set_option maxRecDepth 12000
def clues199 := refs25 18 2 0xe0a1c1c1c1c1c1c1c1c1c2626260b
theorem piece199 : Segment leftIds iso9 (grid leftK199 rightK) clues199 := by decide +kernel
#print axioms piece199
end Q6TwoAxis.Mid25.D9
