import G9_Start
namespace Q6TwoAxis.Mid25.D9
open Stabilizer Cert26.L.Pair25
set_option maxHeartbeats 90000000
set_option maxRecDepth 12000
def clues175 := refs25 18 2 0x210020a0a0a0202020a0208
theorem piece175 : Segment leftIds iso9 (grid leftK175 rightK) clues175 := by decide +kernel
#print axioms piece175
end Q6TwoAxis.Mid25.D9
