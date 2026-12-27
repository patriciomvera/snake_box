import G9_Start
namespace Q6TwoAxis.Mid25.D9
open Stabilizer Cert26.L.Pair25
set_option maxHeartbeats 90000000
set_option maxRecDepth 12000
def clues185 := refs25 18 1 0x202180202021818020e12160a06020e0a0211
theorem piece185 : Segment leftIds iso9 (grid leftK185 rightK) clues185 := by decide +kernel
#print axioms piece185
end Q6TwoAxis.Mid25.D9
