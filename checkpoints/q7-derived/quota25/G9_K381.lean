import G9_Start
namespace Q6TwoAxis.Mid25.D9
open Stabilizer Cert26.L.Pair25
set_option maxHeartbeats 90000000
set_option maxRecDepth 12000
def clues381 := refs25 18 3 0x41c000208161616161604
theorem piece381 : Segment leftIds iso9 (grid leftK381 rightK) clues381 := by decide +kernel
#print axioms piece381
end Q6TwoAxis.Mid25.D9
