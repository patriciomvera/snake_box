import G9_Start
namespace Q6TwoAxis.Mid25.D9
open Stabilizer Cert26.L.Pair25
set_option maxHeartbeats 90000000
set_option maxRecDepth 12000
def clues70 := refs25 18 1 0xc0c0c0c0c0c0c0c0c2626261e1e1e261e1e11
theorem piece70 : Segment leftIds iso9 (grid leftK70 rightK) clues70 := by decide +kernel
#print axioms piece70
end Q6TwoAxis.Mid25.D9
