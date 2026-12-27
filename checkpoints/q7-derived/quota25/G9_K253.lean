import G9_Start
namespace Q6TwoAxis.Mid25.D9
open Stabilizer Cert26.L.Pair25
set_option maxHeartbeats 90000000
set_option maxRecDepth 12000
def clues253 := refs25 18 1 0x101010101010101010080a08080a08080a0811
theorem piece253 : Segment leftIds iso9 (grid leftK253 rightK) clues253 := by decide +kernel
#print axioms piece253
end Q6TwoAxis.Mid25.D9
