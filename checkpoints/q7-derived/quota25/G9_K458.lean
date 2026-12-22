import G9_Start
namespace Q6TwoAxis.Mid25.D9
open Stabilizer Cert26.L.Pair25
set_option maxHeartbeats 90000000
set_option maxRecDepth 12000
def clues458 := refs25 18 1 0x242c2c2c242c2424240c1414140c140c0c0c11
theorem piece458 : Segment leftIds iso9 (grid leftK458 rightK) clues458 := by decide +kernel
#print axioms piece458
end Q6TwoAxis.Mid25.D9
