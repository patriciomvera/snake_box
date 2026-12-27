import G9_Start
namespace Q6TwoAxis.Mid25.D9
open Stabilizer Cert26.L.Pair25
set_option maxHeartbeats 90000000
set_option maxRecDepth 12000
def clues297 := refs25 18 1 0x162a162a162a162a162c2a2a2a2c2a2c2a2a11
theorem piece297 : Segment leftIds iso9 (grid leftK297 rightK) clues297 := by decide +kernel
#print axioms piece297
end Q6TwoAxis.Mid25.D9
