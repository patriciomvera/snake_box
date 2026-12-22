import G105_Start
namespace Q6TwoAxis.Mid25.D105
open Stabilizer Cert26.L.Pair25
set_option maxHeartbeats 90000000
set_option maxRecDepth 12000
def clues178 := refs25 48 8 0x1b8400004100002083a3a1e1e1e1e1e060000820e8e8e8e8e810000a081e1e1e3a1e1e3a06
theorem piece178 : Segment leftIds iso105 (grid leftK178 rightK) clues178 := by decide +kernel
#print axioms piece178
end Q6TwoAxis.Mid25.D105
