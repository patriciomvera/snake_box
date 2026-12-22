import G9_Start
namespace Q6TwoAxis.Mid25.D9
open Stabilizer Cert26.L.Pair25
set_option maxHeartbeats 90000000
set_option maxRecDepth 12000
def clues464 := refs25 18 1 0x100a100a0a100a0a0a12121212121212121211
theorem piece464 : Segment leftIds iso9 (grid leftK464 rightK) clues464 := by decide +kernel
#print axioms piece464
end Q6TwoAxis.Mid25.D9
