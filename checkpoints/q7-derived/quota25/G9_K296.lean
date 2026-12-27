import G9_Start
namespace Q6TwoAxis.Mid25.D9
open Stabilizer Cert26.L.Pair25
set_option maxHeartbeats 90000000
set_option maxRecDepth 12000
def clues296 := refs25 18 3 0x41c0002082a2a2a2a2a04
theorem piece296 : Segment leftIds iso9 (grid leftK296 rightK) clues296 := by decide +kernel
#print axioms piece296
end Q6TwoAxis.Mid25.D9
