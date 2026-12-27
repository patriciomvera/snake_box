import G9_Start
namespace Q6TwoAxis.Mid25.D9
open Stabilizer Cert26.L.Pair25
set_option maxHeartbeats 90000000
set_option maxRecDepth 12000
def clues353 := refs25 18 1 0x16161616161616161620202020202020202011
theorem piece353 : Segment leftIds iso9 (grid leftK353 rightK) clues353 := by decide +kernel
#print axioms piece353
end Q6TwoAxis.Mid25.D9
