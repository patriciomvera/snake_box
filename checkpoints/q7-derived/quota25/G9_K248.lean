import G9_Start
namespace Q6TwoAxis.Mid25.D9
open Stabilizer Cert26.L.Pair25
set_option maxHeartbeats 90000000
set_option maxRecDepth 12000
def clues248 := refs25 18 3 0x41c000208060606060604
theorem piece248 : Segment leftIds iso9 (grid leftK248 rightK) clues248 := by decide +kernel
#print axioms piece248
end Q6TwoAxis.Mid25.D9
