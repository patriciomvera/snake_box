import G105_Start
namespace Q6TwoAxis.Mid25.D105
open Stabilizer Cert26.L.Pair25
set_option maxHeartbeats 90000000
set_option maxRecDepth 12000
def clues4 := refs25 48 5 0x30a000c85800041400020820402020402020204020202020200d
theorem piece4 : Segment leftIds iso105 (grid leftK4 rightK) clues4 := by decide +kernel
#print axioms piece4
end Q6TwoAxis.Mid25.D105
