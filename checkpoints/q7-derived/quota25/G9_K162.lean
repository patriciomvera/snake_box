import G9_Start
namespace Q6TwoAxis.Mid25.D9
open Stabilizer Cert26.L.Pair25
set_option maxHeartbeats 90000000
set_option maxRecDepth 12000
def clues162 := refs25 18 2 0x2100e240e0606060e1c0608
theorem piece162 : Segment leftIds iso9 (grid leftK162 rightK) clues162 := by decide +kernel
#print axioms piece162
end Q6TwoAxis.Mid25.D9
