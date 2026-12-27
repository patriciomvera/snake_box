import G105_Start
namespace Q6TwoAxis.Mid25.D105
open Stabilizer Cert26.L.Pair25
set_option maxHeartbeats 90000000
set_option maxRecDepth 12000
def clues116 := refs25 48 8 0x2820c85858c80c0002080001040b0b0b0b0b02000241000020812361212361212123612121232120d
theorem piece116 : Segment leftIds iso105 (grid leftK116 rightK) clues116 := by decide +kernel
#print axioms piece116
end Q6TwoAxis.Mid25.D105
