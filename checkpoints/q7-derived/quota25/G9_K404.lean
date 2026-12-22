import G9_Start
namespace Q6TwoAxis.Mid25.D9
open Stabilizer Cert26.L.Pair25
set_option maxHeartbeats 90000000
set_option maxRecDepth 12000
def clues404 := refs25 18 1 0x2080808020202020218181818181818181811
theorem piece404 : Segment leftIds iso9 (grid leftK404 rightK) clues404 := by decide +kernel
#print axioms piece404
end Q6TwoAxis.Mid25.D9
