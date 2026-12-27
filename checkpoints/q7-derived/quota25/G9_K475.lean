import G9_Start
namespace Q6TwoAxis.Mid25.D9
open Stabilizer Cert26.L.Pair25
set_option maxHeartbeats 90000000
set_option maxRecDepth 12000
def clues475 := refs25 18 1 0xc1414140c140c0c0c14141414141414141411
theorem piece475 : Segment leftIds iso9 (grid leftK475 rightK) clues475 := by decide +kernel
#print axioms piece475
end Q6TwoAxis.Mid25.D9
