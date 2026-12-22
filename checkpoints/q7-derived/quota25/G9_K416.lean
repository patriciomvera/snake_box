import G9_Start
namespace Q6TwoAxis.Mid25.D9
open Stabilizer Cert26.L.Pair25
set_option maxHeartbeats 90000000
set_option maxRecDepth 12000
def clues416 := refs25 18 3 0x41c000208262626262604
theorem piece416 : Segment leftIds iso9 (grid leftK416 rightK) clues416 := by decide +kernel
#print axioms piece416
end Q6TwoAxis.Mid25.D9
