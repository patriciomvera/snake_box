import G9_Start
namespace Q6TwoAxis.Mid25.D9
open Stabilizer Cert26.L.Pair25
set_option maxHeartbeats 90000000
set_option maxRecDepth 12000
def clues383 := refs25 18 2 0x2102c2c28282c282c282808
theorem piece383 : Segment leftIds iso9 (grid leftK383 rightK) clues383 := by decide +kernel
#print axioms piece383
end Q6TwoAxis.Mid25.D9
