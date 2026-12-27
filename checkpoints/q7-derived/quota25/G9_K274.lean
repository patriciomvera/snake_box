import G9_Start
namespace Q6TwoAxis.Mid25.D9
open Stabilizer Cert26.L.Pair25
set_option maxHeartbeats 90000000
set_option maxRecDepth 12000
def clues274 := refs25 18 1 0x1212121212121212122a2a2a2a2a2a2a2a2a11
theorem piece274 : Segment leftIds iso9 (grid leftK274 rightK) clues274 := by decide +kernel
#print axioms piece274
end Q6TwoAxis.Mid25.D9
