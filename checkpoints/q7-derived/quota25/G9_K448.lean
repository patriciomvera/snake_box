import G9_Start
namespace Q6TwoAxis.Mid25.D9
open Stabilizer Cert26.L.Pair25
set_option maxHeartbeats 90000000
set_option maxRecDepth 12000
def clues448 := refs25 18 1 0x242c2c2c242c2424240e0e0e0e0e0e0e0e0e11
theorem piece448 : Segment leftIds iso9 (grid leftK448 rightK) clues448 := by decide +kernel
#print axioms piece448
end Q6TwoAxis.Mid25.D9
