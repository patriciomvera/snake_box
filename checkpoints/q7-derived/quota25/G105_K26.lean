import G105_Start
namespace Q6TwoAxis.Mid25.D105
open Stabilizer Cert26.L.Pair25
set_option maxHeartbeats 90000000
set_option maxRecDepth 12000
def clues26 := refs25 48 9 0x1000182000008000801000321620200100008200000808080808018000208000000000004
theorem piece26 : Segment leftIds iso105 (grid leftK26 rightK) clues26 := by decide +kernel
#print axioms piece26
end Q6TwoAxis.Mid25.D105
