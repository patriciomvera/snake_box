import G9_Start
namespace Q6TwoAxis.Mid25.D9
open Stabilizer Cert26.L.Pair25
set_option maxHeartbeats 90000000
set_option maxRecDepth 12000
def clues466 := refs25 18 1 0xc0c16160c0c160c0c0c1414140c140c0c0c11
theorem piece466 : Segment leftIds iso9 (grid leftK466 rightK) clues466 := by decide +kernel
#print axioms piece466
end Q6TwoAxis.Mid25.D9
