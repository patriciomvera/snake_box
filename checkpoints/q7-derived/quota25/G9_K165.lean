import G9_Start
namespace Q6TwoAxis.Mid25.D9
open Stabilizer Cert26.L.Pair25
set_option maxHeartbeats 90000000
set_option maxRecDepth 12000
def clues165 := refs25 18 1 0x2080808020202020218181818181818181811
theorem piece165 : Segment leftIds iso9 (grid leftK165 rightK) clues165 := by decide +kernel
#print axioms piece165
end Q6TwoAxis.Mid25.D9
