import G9_Start
namespace Q6TwoAxis.Mid25.D9
open Stabilizer Cert26.L.Pair25
set_option maxHeartbeats 90000000
set_option maxRecDepth 12000
def clues314 := refs25 18 3 0x41c0002082e2e2e2e2e04
theorem piece314 : Segment leftIds iso9 (grid leftK314 rightK) clues314 := by decide +kernel
#print axioms piece314
end Q6TwoAxis.Mid25.D9
