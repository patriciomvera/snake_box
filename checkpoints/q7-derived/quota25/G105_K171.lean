import G105_Start
namespace Q6TwoAxis.Mid25.D105
open Stabilizer Cert26.L.Pair25
set_option maxHeartbeats 90000000
set_option maxRecDepth 12000
def clues171 := refs25 48 10 0x5858020001041e1e16161616160300004107878787878080005041e0e0e1e0180004100002081c1c1c1c1c04
theorem piece171 : Segment leftIds iso105 (grid leftK171 rightK) clues171 := by decide +kernel
#print axioms piece171
end Q6TwoAxis.Mid25.D105
