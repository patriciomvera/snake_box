import G9_Start
namespace Q6TwoAxis.Mid25.D9
open Stabilizer Cert26.L.Pair25
set_option maxHeartbeats 90000000
set_option maxRecDepth 12000
def clues344 := refs25 18 1 0x12121212121212121228282828282828282811
theorem piece344 : Segment leftIds iso9 (grid leftK344 rightK) clues344 := by decide +kernel
#print axioms piece344
end Q6TwoAxis.Mid25.D9
