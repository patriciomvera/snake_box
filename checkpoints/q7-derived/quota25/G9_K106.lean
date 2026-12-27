import G9_Start
namespace Q6TwoAxis.Mid25.D9
open Stabilizer Cert26.L.Pair25
set_option maxHeartbeats 90000000
set_option maxRecDepth 12000
def clues106 := refs25 18 1 0x1e1e1e1e1e1e1e1e1e0e0e0e0e1e1e0e1e1e11
theorem piece106 : Segment leftIds iso9 (grid leftK106 rightK) clues106 := by decide +kernel
#print axioms piece106
end Q6TwoAxis.Mid25.D9
