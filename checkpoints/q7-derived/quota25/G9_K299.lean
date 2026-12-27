import G9_Start
namespace Q6TwoAxis.Mid25.D9
open Stabilizer Cert26.L.Pair25
set_option maxHeartbeats 90000000
set_option maxRecDepth 12000
def clues299 := refs25 18 3 0x41c0002082a2a2a2a2a04
theorem piece299 : Segment leftIds iso9 (grid leftK299 rightK) clues299 := by decide +kernel
#print axioms piece299
end Q6TwoAxis.Mid25.D9
