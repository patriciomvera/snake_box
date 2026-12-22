import G9_Start
namespace Q6TwoAxis.Mid25.D9
open Stabilizer Cert26.L.Pair25
set_option maxHeartbeats 90000000
set_option maxRecDepth 12000
def clues264 := refs25 18 2 0x210102a101010102a2a1008
theorem piece264 : Segment leftIds iso9 (grid leftK264 rightK) clues264 := by decide +kernel
#print axioms piece264
end Q6TwoAxis.Mid25.D9
