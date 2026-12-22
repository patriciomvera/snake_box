import G9_Start
namespace Q6TwoAxis.Mid25.D9
open Stabilizer Cert26.L.Pair25
set_option maxHeartbeats 90000000
set_option maxRecDepth 12000
def clues139 := refs25 18 3 0x41c0002081e1e1e1e1e04
theorem piece139 : Segment leftIds iso9 (grid leftK139 rightK) clues139 := by decide +kernel
#print axioms piece139
end Q6TwoAxis.Mid25.D9
