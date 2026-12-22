import G9_Start
namespace Q6TwoAxis.Mid25.D9
open Stabilizer Cert26.L.Pair25
set_option maxHeartbeats 90000000
set_option maxRecDepth 12000
def clues276 := refs25 18 1 0x80808080808080808102a101010102a2a1011
theorem piece276 : Segment leftIds iso9 (grid leftK276 rightK) clues276 := by decide +kernel
#print axioms piece276
end Q6TwoAxis.Mid25.D9
