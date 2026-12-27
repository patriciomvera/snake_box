import G9_Start
namespace Q6TwoAxis.Mid25.D9
open Stabilizer Cert26.L.Pair25
set_option maxHeartbeats 90000000
set_option maxRecDepth 12000
def clues202 := refs25 18 1 0x1c1c1c1c1c1c1c1c1c0e0e0e0e0e1c0e1c1c11
theorem piece202 : Segment leftIds iso9 (grid leftK202 rightK) clues202 := by decide +kernel
#print axioms piece202
end Q6TwoAxis.Mid25.D9
