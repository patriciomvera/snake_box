import G9_Start
namespace Q6TwoAxis.Mid25.D9
open Stabilizer Cert26.L.Pair25
set_option maxHeartbeats 90000000
set_option maxRecDepth 12000
def clues390 := refs25 18 1 0x12121212121212121228282820282020202011
theorem piece390 : Segment leftIds iso9 (grid leftK390 rightK) clues390 := by decide +kernel
#print axioms piece390
end Q6TwoAxis.Mid25.D9
