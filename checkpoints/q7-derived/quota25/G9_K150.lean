import G9_Start
namespace Q6TwoAxis.Mid25.D9
open Stabilizer Cert26.L.Pair25
set_option maxHeartbeats 90000000
set_option maxRecDepth 12000
def clues150 := refs25 18 1 0x8080808080808080818181818181818181811
theorem piece150 : Segment leftIds iso9 (grid leftK150 rightK) clues150 := by decide +kernel
#print axioms piece150
end Q6TwoAxis.Mid25.D9
