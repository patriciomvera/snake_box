import G9_Start
namespace Q6TwoAxis.Mid25.D9
open Stabilizer Cert26.L.Pair25
set_option maxHeartbeats 90000000
set_option maxRecDepth 12000
def clues328 := refs25 18 3 0x41c000208101010101004
theorem piece328 : Segment leftIds iso9 (grid leftK328 rightK) clues328 := by decide +kernel
#print axioms piece328
end Q6TwoAxis.Mid25.D9
