import G105_Start
namespace Q6TwoAxis.Mid25.D105
open Stabilizer Cert26.L.Pair25
set_option maxHeartbeats 90000000
set_option maxRecDepth 12000
def clues5 := refs25 48 7 0x1010004000208404040404004000483800042c00060830305030503030305030300a
theorem piece5 : Segment leftIds iso105 (grid leftK5 rightK) clues5 := by decide +kernel
#print axioms piece5
end Q6TwoAxis.Mid25.D105
