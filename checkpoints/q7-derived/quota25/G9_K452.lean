import G9_Start
namespace Q6TwoAxis.Mid25.D9
open Stabilizer Cert26.L.Pair25
set_option maxHeartbeats 90000000
set_option maxRecDepth 12000
def clues452 := refs25 18 1 0x1616161616161616160e0e0e0e0e0e0e0e0e11
theorem piece452 : Segment leftIds iso9 (grid leftK452 rightK) clues452 := by decide +kernel
#print axioms piece452
end Q6TwoAxis.Mid25.D9
