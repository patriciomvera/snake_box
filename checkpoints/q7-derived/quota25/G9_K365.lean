import G9_Start
namespace Q6TwoAxis.Mid25.D9
open Stabilizer Cert26.L.Pair25
set_option maxHeartbeats 90000000
set_option maxRecDepth 12000
def clues365 := refs25 18 2 0x210280a280a0a280a0a0a08
theorem piece365 : Segment leftIds iso9 (grid leftK365 rightK) clues365 := by decide +kernel
#print axioms piece365
end Q6TwoAxis.Mid25.D9
