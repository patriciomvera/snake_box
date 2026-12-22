import G9_Start
namespace Q6TwoAxis.Mid25.D9
open Stabilizer Cert26.L.Pair25
set_option maxHeartbeats 90000000
set_option maxRecDepth 12000
def clues321 := refs25 18 3 0x41c000208161616161604
theorem piece321 : Segment leftIds iso9 (grid leftK321 rightK) clues321 := by decide +kernel
#print axioms piece321
end Q6TwoAxis.Mid25.D9
