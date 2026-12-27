import G9_Start
namespace Q6TwoAxis.Mid25.D9
open Stabilizer Cert26.L.Pair25
set_option maxHeartbeats 90000000
set_option maxRecDepth 12000
def clues125 := refs25 18 1 0xe240e041e1e0404040c0c26040c1e04040411
theorem piece125 : Segment leftIds iso9 (grid leftK125 rightK) clues125 := by decide +kernel
#print axioms piece125
end Q6TwoAxis.Mid25.D9
