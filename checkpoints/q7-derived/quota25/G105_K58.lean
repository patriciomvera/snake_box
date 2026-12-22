import G105_Start
namespace Q6TwoAxis.Mid25.D105
open Stabilizer Cert26.L.Pair25
set_option maxHeartbeats 90000000
set_option maxRecDepth 12000
def clues58 := refs25 48 8 0x29290080004107474a4a4a4a4a40c000104212121211d1d1d1d1d040000424000208424242424204
theorem piece58 : Segment leftIds iso105 (grid leftK58 rightK) clues58 := by decide +kernel
#print axioms piece58
end Q6TwoAxis.Mid25.D105
