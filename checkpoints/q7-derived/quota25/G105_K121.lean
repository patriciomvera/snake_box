import G105_Start
namespace Q6TwoAxis.Mid25.D105
open Stabilizer Cert26.L.Pair25
set_option maxHeartbeats 90000000
set_option maxRecDepth 12000
def clues121 := refs25 48 5 0x2800000182028a02828282814000a082c0c0c3c0c0c4c1c0c0c4c1c4c4c4c5c4c4c4c5c4c4c4c5c1c1c1c3c1c1c3c1e
theorem piece121 : Segment leftIds iso105 (grid leftK121 rightK) clues121 := by decide +kernel
#print axioms piece121
end Q6TwoAxis.Mid25.D105
