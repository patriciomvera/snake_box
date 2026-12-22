import G105_Start
namespace Q6TwoAxis.Mid25.D105
open Stabilizer Cert26.L.Pair25
set_option maxHeartbeats 90000000
set_option maxRecDepth 12000
def clues135 := refs25 48 5 0x3a3838583858383838583838380c0001820282020a020a0202020a0202020e8e8e968e968480006080a0a0a2a0a2a05
theorem piece135 : Segment leftIds iso105 (grid leftK135 rightK) clues135 := by decide +kernel
#print axioms piece135
end Q6TwoAxis.Mid25.D105
