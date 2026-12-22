import G9_Start
namespace Q6TwoAxis.Mid25.D9
open Stabilizer Cert26.L.Pair25
set_option maxHeartbeats 90000000
set_option maxRecDepth 12000
def clues193 := refs25 18 2 0x210061c060606061c1c0608
theorem piece193 : Segment leftIds iso9 (grid leftK193 rightK) clues193 := by decide +kernel
#print axioms piece193
end Q6TwoAxis.Mid25.D9
