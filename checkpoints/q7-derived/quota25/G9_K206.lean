import G9_Start
namespace Q6TwoAxis.Mid25.D9
open Stabilizer Cert26.L.Pair25
set_option maxHeartbeats 90000000
set_option maxRecDepth 12000
def clues206 := refs25 18 1 0x6060606060606060618181818181818181811
theorem piece206 : Segment leftIds iso9 (grid leftK206 rightK) clues206 := by decide +kernel
#print axioms piece206
end Q6TwoAxis.Mid25.D9
