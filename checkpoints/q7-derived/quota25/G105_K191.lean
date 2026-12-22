import G105_Start
namespace Q6TwoAxis.Mid25.D105
open Stabilizer Cert26.L.Pair25
set_option maxHeartbeats 90000000
set_option maxRecDepth 12000
def clues191 := refs25 48 7 0x7070e0080002081c381c020001828707070f07070f018000a0a5a4a4a4a5a4a4a4a5a4a4a4a4a5c4a4a4a5c11
theorem piece191 : Segment leftIds iso105 (grid leftK191 rightK) clues191 := by decide +kernel
#print axioms piece191
end Q6TwoAxis.Mid25.D105
