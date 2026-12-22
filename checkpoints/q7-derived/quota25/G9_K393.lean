import G9_Start
namespace Q6TwoAxis.Mid25.D9
open Stabilizer Cert26.L.Pair25
set_option maxHeartbeats 90000000
set_option maxRecDepth 12000
def clues393 := refs25 18 1 0x1212281228281212121212120a0a0a120a0a11
theorem piece393 : Segment leftIds iso9 (grid leftK393 rightK) clues393 := by decide +kernel
#print axioms piece393
end Q6TwoAxis.Mid25.D9
