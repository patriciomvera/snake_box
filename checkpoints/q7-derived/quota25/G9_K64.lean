import G9_Start
namespace Q6TwoAxis.Mid25.D9
open Stabilizer Cert26.L.Pair25
set_option maxHeartbeats 90000000
set_option maxRecDepth 12000
def clues64 := refs25 18 1 0x20202020202020202000000000000000000011
theorem piece64 : Segment leftIds iso9 (grid leftK64 rightK) clues64 := by decide +kernel
#print axioms piece64
end Q6TwoAxis.Mid25.D9
