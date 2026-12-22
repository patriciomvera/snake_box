import G105_Start
namespace Q6TwoAxis.Mid25.D105
open Stabilizer Cert26.L.Pair25
set_option maxHeartbeats 90000000
set_option maxRecDepth 12000
def clues154 := refs25 48 9 0x310b1c1c008000410383870707070700c0001040e000001c140002081c1c381c1c04
theorem piece154 : Segment leftIds iso105 (grid leftK154 rightK) clues154 := by decide +kernel
#print axioms piece154
end Q6TwoAxis.Mid25.D105
