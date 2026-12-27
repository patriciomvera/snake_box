import G9_Start
namespace Q6TwoAxis.Mid25.D9
open Stabilizer Cert26.L.Pair25
set_option maxHeartbeats 90000000
set_option maxRecDepth 12000
def clues402 := refs25 18 1 0x80808000800000004020000060204000011
theorem piece402 : Segment leftIds iso9 (grid leftK402 rightK) clues402 := by decide +kernel
#print axioms piece402
end Q6TwoAxis.Mid25.D9
