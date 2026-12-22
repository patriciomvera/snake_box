import G105_Start
namespace Q6TwoAxis.Mid25.D105
open Stabilizer Cert26.L.Pair25
set_option maxHeartbeats 90000000
set_option maxRecDepth 12000
def clues100 := refs25 48 7 0x41c00020e5046464650040000830000424000208464646464604
theorem piece100 : Segment leftIds iso105 (grid leftK100 rightK) clues100 := by decide +kernel
#print axioms piece100
end Q6TwoAxis.Mid25.D105
