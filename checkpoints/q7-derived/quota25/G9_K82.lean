import G9_Start
namespace Q6TwoAxis.Mid25.D9
open Stabilizer Cert26.L.Pair25
set_option maxHeartbeats 90000000
set_option maxRecDepth 12000
def clues82 := refs25 18 1 0xa200a1a1a0000000a0a0a0a0a0a0a0a0a11
theorem piece82 : Segment leftIds iso9 (grid leftK82 rightK) clues82 := by decide +kernel
#print axioms piece82
end Q6TwoAxis.Mid25.D9
