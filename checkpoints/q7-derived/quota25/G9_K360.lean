import G9_Start
namespace Q6TwoAxis.Mid25.D9
open Stabilizer Cert26.L.Pair25
set_option maxHeartbeats 90000000
set_option maxRecDepth 12000
def clues360 := refs25 18 1 0x2828282828282828280a0a0a0a0a0a0a0a0a11
theorem piece360 : Segment leftIds iso9 (grid leftK360 rightK) clues360 := by decide +kernel
#print axioms piece360
end Q6TwoAxis.Mid25.D9
