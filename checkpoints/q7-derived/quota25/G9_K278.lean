import G9_Start
namespace Q6TwoAxis.Mid25.D9
open Stabilizer Cert26.L.Pair25
set_option maxHeartbeats 90000000
set_option maxRecDepth 12000
def clues278 := refs25 18 1 0x8220808220808220822222222222222222211
theorem piece278 : Segment leftIds iso9 (grid leftK278 rightK) clues278 := by decide +kernel
#print axioms piece278
end Q6TwoAxis.Mid25.D9
