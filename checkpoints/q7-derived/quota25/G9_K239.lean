import G9_Start
namespace Q6TwoAxis.Mid25.D9
open Stabilizer Cert26.L.Pair25
set_option maxHeartbeats 90000000
set_option maxRecDepth 12000
def clues239 := refs25 18 2 0x2100e0e0e0606060e060608
theorem piece239 : Segment leftIds iso9 (grid leftK239 rightK) clues239 := by decide +kernel
#print axioms piece239
end Q6TwoAxis.Mid25.D9
