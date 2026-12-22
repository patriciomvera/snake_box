import G9_Start
namespace Q6TwoAxis.Mid25.D9
open Stabilizer Cert26.L.Pair25
set_option maxHeartbeats 90000000
set_option maxRecDepth 12000
def clues306 := refs25 18 2 0x2102a2a2a2222222a222208
theorem piece306 : Segment leftIds iso9 (grid leftK306 rightK) clues306 := by decide +kernel
#print axioms piece306
end Q6TwoAxis.Mid25.D9
