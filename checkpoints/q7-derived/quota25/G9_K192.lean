import G9_Start
namespace Q6TwoAxis.Mid25.D9
open Stabilizer Cert26.L.Pair25
set_option maxHeartbeats 90000000
set_option maxRecDepth 12000
def clues192 := refs25 18 1 0x20a200a0202180a020a0a0a0a0a0a0a0a0a11
theorem piece192 : Segment leftIds iso9 (grid leftK192 rightK) clues192 := by decide +kernel
#print axioms piece192
end Q6TwoAxis.Mid25.D9
