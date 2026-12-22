import G9_Start
namespace Q6TwoAxis.Mid25.D9
open Stabilizer Cert26.L.Pair25
set_option maxHeartbeats 90000000
set_option maxRecDepth 12000
def clues358 := refs25 18 1 0x12121212121212121228282828282828282811
theorem piece358 : Segment leftIds iso9 (grid leftK358 rightK) clues358 := by decide +kernel
#print axioms piece358
end Q6TwoAxis.Mid25.D9
