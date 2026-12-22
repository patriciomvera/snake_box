import G9_Start
namespace Q6TwoAxis.Mid25.D9
open Stabilizer Cert26.L.Pair25
set_option maxHeartbeats 90000000
set_option maxRecDepth 12000
def clues332 := refs25 18 3 0x41c0002082a2a2a2a2a04
theorem piece332 : Segment leftIds iso9 (grid leftK332 rightK) clues332 := by decide +kernel
#print axioms piece332
end Q6TwoAxis.Mid25.D9
