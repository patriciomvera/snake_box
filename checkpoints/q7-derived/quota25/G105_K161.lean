import G105_Start
namespace Q6TwoAxis.Mid25.D105
open Stabilizer Cert26.L.Pair25
set_option maxHeartbeats 90000000
set_option maxRecDepth 12000
def clues161 := refs25 48 6 0x3a0e000307000082078787878f8100002084850484848484848505050501e1e1e1e1e10
theorem piece161 : Segment leftIds iso105 (grid leftK161 rightK) clues161 := by decide +kernel
#print axioms piece161
end Q6TwoAxis.Mid25.D105
