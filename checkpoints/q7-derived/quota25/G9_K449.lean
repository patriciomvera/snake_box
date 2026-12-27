import G9_Start
namespace Q6TwoAxis.Mid25.D9
open Stabilizer Cert26.L.Pair25
set_option maxHeartbeats 90000000
set_option maxRecDepth 12000
def clues449 := refs25 18 1 0x24242424242424242416161616161616161611
theorem piece449 : Segment leftIds iso9 (grid leftK449 rightK) clues449 := by decide +kernel
#print axioms piece449
end Q6TwoAxis.Mid25.D9
