import G9_Start
namespace Q6TwoAxis.Mid25.D9
open Stabilizer Cert26.L.Pair25
set_option maxHeartbeats 90000000
set_option maxRecDepth 12000
def clues500 := refs25 9 1 0x14121010141016121008
theorem piece500 : Segment leftIds iso9 (grid leftK500 rightK) clues500 := by decide +kernel
#print axioms piece500
end Q6TwoAxis.Mid25.D9
