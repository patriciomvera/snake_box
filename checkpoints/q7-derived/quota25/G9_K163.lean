import G9_Start
namespace Q6TwoAxis.Mid25.D9
open Stabilizer Cert26.L.Pair25
set_option maxHeartbeats 90000000
set_option maxRecDepth 12000
def clues163 := refs25 18 1 0x8080808180818181802021802020218180211
theorem piece163 : Segment leftIds iso9 (grid leftK163 rightK) clues163 := by decide +kernel
#print axioms piece163
end Q6TwoAxis.Mid25.D9
