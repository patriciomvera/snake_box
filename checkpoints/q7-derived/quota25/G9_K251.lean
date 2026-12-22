import G9_Start
namespace Q6TwoAxis.Mid25.D9
open Stabilizer Cert26.L.Pair25
set_option maxHeartbeats 90000000
set_option maxRecDepth 12000
def clues251 := refs25 18 3 0x2410000a080602060206021c1807
theorem piece251 : Segment leftIds iso9 (grid leftK251 rightK) clues251 := by decide +kernel
#print axioms piece251
end Q6TwoAxis.Mid25.D9
