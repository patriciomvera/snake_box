import G9_Start
namespace Q6TwoAxis.Mid25.D9
open Stabilizer Cert26.L.Pair25
set_option maxHeartbeats 90000000
set_option maxRecDepth 12000
def clues398 := refs25 18 2 0x2100c142e140c14260c0c08
theorem piece398 : Segment leftIds iso9 (grid leftK398 rightK) clues398 := by decide +kernel
#print axioms piece398
end Q6TwoAxis.Mid25.D9
