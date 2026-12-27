import G9_Start
namespace Q6TwoAxis.Mid25.D9
open Stabilizer Cert26.L.Pair25
set_option maxHeartbeats 90000000
set_option maxRecDepth 12000
def clues41 := refs25 18 1 0x80808000800000008080808080808080811
theorem piece41 : Segment leftIds iso9 (grid leftK41 rightK) clues41 := by decide +kernel
#print axioms piece41
end Q6TwoAxis.Mid25.D9
