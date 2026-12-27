import G9_Start
namespace Q6TwoAxis.Mid25.D9
open Stabilizer Cert26.L.Pair25
set_option maxHeartbeats 90000000
set_option maxRecDepth 12000
def clues451 := refs25 18 3 0x58585838383858381c0002080e0e0e0e0e04
theorem piece451 : Segment leftIds iso9 (grid leftK451 rightK) clues451 := by decide +kernel
#print axioms piece451
end Q6TwoAxis.Mid25.D9
