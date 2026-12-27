import G9_Start
namespace Q6TwoAxis.Mid25.D9
open Stabilizer Cert26.L.Pair25
set_option maxHeartbeats 90000000
set_option maxRecDepth 12000
def clues467 := refs25 18 1 0x2424242424242424240c0c0c0c0c0c0c0c0c11
theorem piece467 : Segment leftIds iso9 (grid leftK467 rightK) clues467 := by decide +kernel
#print axioms piece467
end Q6TwoAxis.Mid25.D9
