import G9_Start
namespace Q6TwoAxis.Mid25.D9
open Stabilizer Cert26.L.Pair25
set_option maxHeartbeats 90000000
set_option maxRecDepth 12000
def clues249 := refs25 18 3 0x41c000208060606060604
theorem piece249 : Segment leftIds iso9 (grid leftK249 rightK) clues249 := by decide +kernel
#print axioms piece249
end Q6TwoAxis.Mid25.D9
