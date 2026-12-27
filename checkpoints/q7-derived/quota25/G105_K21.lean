import G105_Start
namespace Q6TwoAxis.Mid25.D105
open Stabilizer Cert26.L.Pair25
set_option maxHeartbeats 90000000
set_option maxRecDepth 12000
def clues21 := refs25 48 5 0x5e2200000000002200000022000c00018208080812080812121212080808080f978f8f8f8f84c000208202020202004
theorem piece21 : Segment leftIds iso105 (grid leftK21 rightK) clues21 := by decide +kernel
#print axioms piece21
end Q6TwoAxis.Mid25.D105
