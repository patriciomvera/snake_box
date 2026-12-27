import G9_Start
namespace Q6TwoAxis.Mid25.D9
open Stabilizer Cert26.L.Pair25
set_option maxHeartbeats 90000000
set_option maxRecDepth 12000
def clues362 := refs25 18 3 0x41c0002080a0a0a0a0a04
theorem piece362 : Segment leftIds iso9 (grid leftK362 rightK) clues362 := by decide +kernel
#print axioms piece362
end Q6TwoAxis.Mid25.D9
