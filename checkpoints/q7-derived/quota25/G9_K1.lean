import G9_Start
namespace Q6TwoAxis.Mid25.D9
open Stabilizer Cert26.L.Pair25
set_option maxHeartbeats 90000000
set_option maxRecDepth 12000
def clues1 := refs25 18 1 0x40400001e1a0400001a1a1a1a1a1a1a1a1a11
theorem piece1 : Segment leftIds iso9 (grid leftK1 rightK) clues1 := by decide +kernel
#print axioms piece1
end Q6TwoAxis.Mid25.D9
