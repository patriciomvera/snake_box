import G9_Start
namespace Q6TwoAxis.Mid25.D9
open Stabilizer Cert26.L.Pair25
set_option maxHeartbeats 90000000
set_option maxRecDepth 12000
def clues457 := refs25 18 1 0x14121212141214121206060606060606060611
theorem piece457 : Segment leftIds iso9 (grid leftK457 rightK) clues457 := by decide +kernel
#print axioms piece457
end Q6TwoAxis.Mid25.D9
