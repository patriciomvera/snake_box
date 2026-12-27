import G9_Start
namespace Q6TwoAxis.Mid25.D9
open Stabilizer Cert26.L.Pair25
set_option maxHeartbeats 90000000
set_option maxRecDepth 12000
def clues403 := refs25 18 4 0x382028282808000208000000000004
theorem piece403 : Segment leftIds iso9 (grid leftK403 rightK) clues403 := by decide +kernel
#print axioms piece403
end Q6TwoAxis.Mid25.D9
