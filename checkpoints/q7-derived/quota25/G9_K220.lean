import G9_Start
namespace Q6TwoAxis.Mid25.D9
open Stabilizer Cert26.L.Pair25
set_option maxHeartbeats 90000000
set_option maxRecDepth 12000
def clues220 := refs25 18 3 0x1808080800020c060206020602060207
theorem piece220 : Segment leftIds iso9 (grid leftK220 rightK) clues220 := by decide +kernel
#print axioms piece220
end Q6TwoAxis.Mid25.D9
