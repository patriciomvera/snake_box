import G9_Start
namespace Q6TwoAxis.Mid25.D9
open Stabilizer Cert26.L.Pair25
set_option maxHeartbeats 90000000
set_option maxRecDepth 12000
def clues363 := refs25 18 1 0xa0a0a0a0a0a0a0a0a1212120a0a0a120a0a11
theorem piece363 : Segment leftIds iso9 (grid leftK363 rightK) clues363 := by decide +kernel
#print axioms piece363
end Q6TwoAxis.Mid25.D9
