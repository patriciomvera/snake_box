import G9_Start
namespace Q6TwoAxis.Mid25.D9
open Stabilizer Cert26.L.Pair25
set_option maxHeartbeats 90000000
set_option maxRecDepth 12000
def clues238 := refs25 18 3 0x41c0002080e0e0e0e0e04
theorem piece238 : Segment leftIds iso9 (grid leftK238 rightK) clues238 := by decide +kernel
#print axioms piece238
end Q6TwoAxis.Mid25.D9
