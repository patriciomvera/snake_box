import G9_Start
namespace Q6TwoAxis.Mid25.D9
open Stabilizer Cert26.L.Pair25
set_option maxHeartbeats 90000000
set_option maxRecDepth 12000
def clues268 := refs25 18 3 0x48402028202028201c000208101010101004
theorem piece268 : Segment leftIds iso9 (grid leftK268 rightK) clues268 := by decide +kernel
#print axioms piece268
end Q6TwoAxis.Mid25.D9
