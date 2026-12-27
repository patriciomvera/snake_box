import G9_Start
namespace Q6TwoAxis.Mid25.D9
open Stabilizer Cert26.L.Pair25
set_option maxHeartbeats 90000000
set_option maxRecDepth 12000
def clues283 := refs25 18 1 0x1610101016101610102c2c10102c102c101011
theorem piece283 : Segment leftIds iso9 (grid leftK283 rightK) clues283 := by decide +kernel
#print axioms piece283
end Q6TwoAxis.Mid25.D9
