import G9_Start
namespace Q6TwoAxis.Mid25.D9
open Stabilizer Cert26.L.Pair25
set_option maxHeartbeats 90000000
set_option maxRecDepth 12000
def clues240 := refs25 18 1 0x2424242424242424240e240e0e240e0e240e11
theorem piece240 : Segment leftIds iso9 (grid leftK240 rightK) clues240 := by decide +kernel
#print axioms piece240
end Q6TwoAxis.Mid25.D9
