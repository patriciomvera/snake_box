import G105_Start
namespace Q6TwoAxis.Mid25.D105
open Stabilizer Cert26.L.Pair25
set_option maxHeartbeats 90000000
set_option maxRecDepth 12000
def clues131 := refs25 48 6 0x5c246c24247c3434346c24242418000304171717170717070707070480004240002082e2e2e2e2e04
theorem piece131 : Segment leftIds iso105 (grid leftK131 rightK) clues131 := by decide +kernel
#print axioms piece131
end Q6TwoAxis.Mid25.D105
