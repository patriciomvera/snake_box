import G9_Start
namespace Q6TwoAxis.Mid25.D9
open Stabilizer Cert26.L.Pair25
set_option maxHeartbeats 90000000
set_option maxRecDepth 12000
def clues217 := refs25 18 3 0x41c000208060606060604
theorem piece217 : Segment leftIds iso9 (grid leftK217 rightK) clues217 := by decide +kernel
#print axioms piece217
end Q6TwoAxis.Mid25.D9
