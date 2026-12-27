import G9_Start
namespace Q6TwoAxis.Mid25.D9
open Stabilizer Cert26.L.Pair25
set_option maxHeartbeats 90000000
set_option maxRecDepth 12000
def clues364 := refs25 18 1 0x1212121212121212120a0a0a0a0a0a0a0a0a11
theorem piece364 : Segment leftIds iso9 (grid leftK364 rightK) clues364 := by decide +kernel
#print axioms piece364
end Q6TwoAxis.Mid25.D9
