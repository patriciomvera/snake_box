import G9_Start
namespace Q6TwoAxis.Mid25.D9
open Stabilizer Cert26.L.Pair25
set_option maxHeartbeats 90000000
set_option maxRecDepth 12000
def clues53 := refs25 18 1 0x808080008000000001a00001a1a00000011
theorem piece53 : Segment leftIds iso9 (grid leftK53 rightK) clues53 := by decide +kernel
#print axioms piece53
end Q6TwoAxis.Mid25.D9
