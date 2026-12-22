import G9_Start
namespace Q6TwoAxis.Mid25.D9
open Stabilizer Cert26.L.Pair25
set_option maxHeartbeats 90000000
set_option maxRecDepth 12000
def clues90 := refs25 18 3 0x41c000208040404040404
theorem piece90 : Segment leftIds iso9 (grid leftK90 rightK) clues90 := by decide +kernel
#print axioms piece90
end Q6TwoAxis.Mid25.D9
