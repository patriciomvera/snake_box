import G9_Start
namespace Q6TwoAxis.Mid25.D9
open Stabilizer Cert26.L.Pair25
set_option maxHeartbeats 90000000
set_option maxRecDepth 12000
def clues232 := refs25 18 1 0xc0c260c0c26260c0c06060606060606060611
theorem piece232 : Segment leftIds iso9 (grid leftK232 rightK) clues232 := by decide +kernel
#print axioms piece232
end Q6TwoAxis.Mid25.D9
