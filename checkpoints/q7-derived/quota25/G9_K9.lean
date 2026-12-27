import G9_Start
namespace Q6TwoAxis.Mid25.D9
open Stabilizer Cert26.L.Pair25
set_option maxHeartbeats 90000000
set_option maxRecDepth 12000
def clues9 := refs25 18 2 0x208020218020202181802020202020c
theorem piece9 : Segment leftIds iso9 (grid leftK9 rightK) clues9 := by decide +kernel
#print axioms piece9
end Q6TwoAxis.Mid25.D9
