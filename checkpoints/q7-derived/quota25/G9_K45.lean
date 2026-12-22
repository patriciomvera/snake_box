import G9_Start
namespace Q6TwoAxis.Mid25.D9
open Stabilizer Cert26.L.Pair25
set_option maxHeartbeats 90000000
set_option maxRecDepth 12000
def clues45 := refs25 18 1 0x1a2222221a1a1a221a22222222222222222211
theorem piece45 : Segment leftIds iso9 (grid leftK45 rightK) clues45 := by decide +kernel
#print axioms piece45
end Q6TwoAxis.Mid25.D9
