import G9_Start
namespace Q6TwoAxis.Mid25.D9
open Stabilizer Cert26.L.Pair25
set_option maxHeartbeats 90000000
set_option maxRecDepth 12000
def clues307 := refs25 18 1 0x14141414141414141422222222222222222211
theorem piece307 : Segment leftIds iso9 (grid leftK307 rightK) clues307 := by decide +kernel
#print axioms piece307
end Q6TwoAxis.Mid25.D9
