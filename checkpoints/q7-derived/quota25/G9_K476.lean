import G9_Start
namespace Q6TwoAxis.Mid25.D9
open Stabilizer Cert26.L.Pair25
set_option maxHeartbeats 90000000
set_option maxRecDepth 12000
def clues476 := refs25 18 1 0xc0c2e2e0c0c2e0c0c0c1414140c140c0c0c11
theorem piece476 : Segment leftIds iso9 (grid leftK476 rightK) clues476 := by decide +kernel
#print axioms piece476
end Q6TwoAxis.Mid25.D9
