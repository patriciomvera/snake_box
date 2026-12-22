import G9_Start
namespace Q6TwoAxis.Mid25.D9
open Stabilizer Cert26.L.Pair25
set_option maxHeartbeats 90000000
set_option maxRecDepth 12000
def clues203 := refs25 18 3 0x41c0002081c1c1c1c1c04
theorem piece203 : Segment leftIds iso9 (grid leftK203 rightK) clues203 := by decide +kernel
#print axioms piece203
end Q6TwoAxis.Mid25.D9
