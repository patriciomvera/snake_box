import G9_Start
namespace Q6TwoAxis.Mid25.D9
open Stabilizer Cert26.L.Pair25
set_option maxHeartbeats 90000000
set_option maxRecDepth 12000
def clues305 := refs25 18 2 0x21010221010101010222208
theorem piece305 : Segment leftIds iso9 (grid leftK305 rightK) clues305 := by decide +kernel
#print axioms piece305
end Q6TwoAxis.Mid25.D9
