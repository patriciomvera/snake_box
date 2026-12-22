import G9_Start
namespace Q6TwoAxis.Mid25.D9
open Stabilizer Cert26.L.Pair25
set_option maxHeartbeats 90000000
set_option maxRecDepth 12000
def clues130 := refs25 18 1 0x2424242424242424240e240e0e240e0e240e11
theorem piece130 : Segment leftIds iso9 (grid leftK130 rightK) clues130 := by decide +kernel
#print axioms piece130
end Q6TwoAxis.Mid25.D9
