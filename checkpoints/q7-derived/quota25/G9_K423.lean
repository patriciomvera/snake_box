import G9_Start
namespace Q6TwoAxis.Mid25.D9
open Stabilizer Cert26.L.Pair25
set_option maxHeartbeats 90000000
set_option maxRecDepth 12000
def clues423 := refs25 18 3 0x58585838383858381c0002080e0e0e0e0e04
theorem piece423 : Segment leftIds iso9 (grid leftK423 rightK) clues423 := by decide +kernel
#print axioms piece423
end Q6TwoAxis.Mid25.D9
