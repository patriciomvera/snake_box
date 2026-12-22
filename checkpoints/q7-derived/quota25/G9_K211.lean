import G9_Start
namespace Q6TwoAxis.Mid25.D9
open Stabilizer Cert26.L.Pair25
set_option maxHeartbeats 90000000
set_option maxRecDepth 12000
def clues211 := refs25 18 1 0x1c1c1c1c1c1c1c1c1c0e0e0e0e0e0e0e0e0e11
theorem piece211 : Segment leftIds iso9 (grid leftK211 rightK) clues211 := by decide +kernel
#print axioms piece211
end Q6TwoAxis.Mid25.D9
