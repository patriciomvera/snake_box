import G9_Start
namespace Q6TwoAxis.Mid25.D9
open Stabilizer Cert26.L.Pair25
set_option maxHeartbeats 90000000
set_option maxRecDepth 12000
def clues271 := refs25 18 1 0x2a2a2a2222222a222212121212121212121211
theorem piece271 : Segment leftIds iso9 (grid leftK271 rightK) clues271 := by decide +kernel
#print axioms piece271
end Q6TwoAxis.Mid25.D9
