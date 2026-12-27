import G105_Start
namespace Q6TwoAxis.Mid25.D105
open Stabilizer Cert26.L.Pair25
set_option maxHeartbeats 90000000
set_option maxRecDepth 12000
def clues128 := refs25 48 7 0x1212121792121217921212028000208000109000082068697979797978180002081a1a1a1a1a04
theorem piece128 : Segment leftIds iso105 (grid leftK128 rightK) clues128 := by decide +kernel
#print axioms piece128
end Q6TwoAxis.Mid25.D105
