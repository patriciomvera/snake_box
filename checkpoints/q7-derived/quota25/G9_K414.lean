import G9_Start
namespace Q6TwoAxis.Mid25.D9
open Stabilizer Cert26.L.Pair25
set_option maxHeartbeats 90000000
set_option maxRecDepth 12000
def clues414 := refs25 18 3 0x41c0002080c0c0c0c0c04
theorem piece414 : Segment leftIds iso9 (grid leftK414 rightK) clues414 := by decide +kernel
#print axioms piece414
end Q6TwoAxis.Mid25.D9
