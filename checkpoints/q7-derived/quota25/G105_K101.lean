import G105_Start
namespace Q6TwoAxis.Mid25.D105
open Stabilizer Cert26.L.Pair25
set_option maxHeartbeats 90000000
set_option maxRecDepth 12000
def clues101 := refs25 48 8 0x2b2b0080004108c8c8cacacacacac0e000104232300800142400020e464656464646564607
theorem piece101 : Segment leftIds iso105 (grid leftK101 rightK) clues101 := by decide +kernel
#print axioms piece101
end Q6TwoAxis.Mid25.D105
