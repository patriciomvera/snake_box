import G9_Start
namespace Q6TwoAxis.Mid25.D9
open Stabilizer Cert26.L.Pair25
set_option maxHeartbeats 90000000
set_option maxRecDepth 12000
def clues42 := refs25 18 1 0x1a2222221a1a1a221a00080808000800000011
theorem piece42 : Segment leftIds iso9 (grid leftK42 rightK) clues42 := by decide +kernel
#print axioms piece42
end Q6TwoAxis.Mid25.D9
