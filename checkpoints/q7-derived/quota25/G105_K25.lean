import G105_Start
namespace Q6TwoAxis.Mid25.D105
open Stabilizer Cert26.L.Pair25
set_option maxHeartbeats 90000000
set_option maxRecDepth 12000
def clues25 := refs25 48 5 0x20000200020000000200000000c0001820b8b03030303030b0303030b030080808880888480006080e2e0e0e0e0e05
theorem piece25 : Segment leftIds iso105 (grid leftK25 rightK) clues25 := by decide +kernel
#print axioms piece25
end Q6TwoAxis.Mid25.D105
