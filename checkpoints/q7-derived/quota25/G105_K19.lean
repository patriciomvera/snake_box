import G105_Start
namespace Q6TwoAxis.Mid25.D105
open Stabilizer Cert26.L.Pair25
set_option maxHeartbeats 90000000
set_option maxRecDepth 12000
def clues19 := refs25 48 6 0x420e0017050000821280000060c2200000000002200000022004a2222224a4a4a4a2214
theorem piece19 : Segment leftIds iso105 (grid leftK19 rightK) clues19 := by decide +kernel
#print axioms piece19
end Q6TwoAxis.Mid25.D105
