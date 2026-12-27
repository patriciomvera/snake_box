import G105_Start
namespace Q6TwoAxis.Mid25.D105
open Stabilizer Cert26.L.Pair25
set_option maxHeartbeats 90000000
set_option maxRecDepth 12000
def clues185 := refs25 48 1 0x818080808180808081808084858484848584848485848481838181838181818381818180808280828080808280808082f
theorem piece185 : Segment leftIds iso105 (grid leftK185 rightK) clues185 := by decide +kernel
#print axioms piece185
end Q6TwoAxis.Mid25.D105
