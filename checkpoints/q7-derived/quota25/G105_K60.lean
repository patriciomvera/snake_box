import G105_Start
namespace Q6TwoAxis.Mid25.D105
open Stabilizer Cert26.L.Pair25
set_option maxHeartbeats 90000000
set_option maxRecDepth 12000
def clues60 := refs25 48 9 0x190b00008280004108888888806000104220000004100002082c2c2c2c2c04
theorem piece60 : Segment leftIds iso105 (grid leftK60 rightK) clues60 := by decide +kernel
#print axioms piece60
end Q6TwoAxis.Mid25.D105
