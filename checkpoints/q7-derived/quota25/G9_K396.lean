import G9_Start
namespace Q6TwoAxis.Mid25.D9
open Stabilizer Cert26.L.Pair25
set_option maxHeartbeats 90000000
set_option maxRecDepth 12000
def clues396 := refs25 18 1 0x2626262626262626260c0c0c0c0c0c0c0c0c11
theorem piece396 : Segment leftIds iso9 (grid leftK396 rightK) clues396 := by decide +kernel
#print axioms piece396
end Q6TwoAxis.Mid25.D9
