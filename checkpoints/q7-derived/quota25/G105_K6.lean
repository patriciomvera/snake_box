import G105_Start
namespace Q6TwoAxis.Mid25.D105
open Stabilizer Cert26.L.Pair25
set_option maxHeartbeats 90000000
set_option maxRecDepth 12000
def clues6 := refs25 48 5 0x30300100008214140c0c0c0c0c01800020800002000200000002000000000302000401000004010000050505050501c
theorem piece6 : Segment leftIds iso105 (grid leftK6 rightK) clues6 := by decide +kernel
#print axioms piece6
end Q6TwoAxis.Mid25.D105
