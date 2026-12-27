import G105_Start
namespace Q6TwoAxis.Mid25.D105
open Stabilizer Cert26.L.Pair25
set_option maxHeartbeats 90000000
set_option maxRecDepth 12000
def clues163 := refs25 48 6 0x22e0c0c010000820b8b83030303030180002082e2e2e2e2e04
theorem piece163 : Segment leftIds iso105 (grid leftK163 rightK) clues163 := by decide +kernel
#print axioms piece163
end Q6TwoAxis.Mid25.D105
