import G105_Start
namespace Q6TwoAxis.Mid25.D105
open Stabilizer Cert26.L.Pair25
set_option maxHeartbeats 90000000
set_option maxRecDepth 12000
def clues162 := refs25 48 1 0xc0c2e0c2e0c0c0c2e0c0c0c46465e465e5e5e5e464646464646465046464650464646505e4848485e4848485e4848482f
theorem piece162 : Segment leftIds iso105 (grid leftK162 rightK) clues162 := by decide +kernel
#print axioms piece162
end Q6TwoAxis.Mid25.D105
