import G9_Start
namespace Q6TwoAxis.Mid25.D9
open Stabilizer Cert26.L.Pair25
set_option maxHeartbeats 90000000
set_option maxRecDepth 12000
def clues275 := refs25 18 1 0x102a101010102a2a10101210080a08080a0811
theorem piece275 : Segment leftIds iso9 (grid leftK275 rightK) clues275 := by decide +kernel
#print axioms piece275
end Q6TwoAxis.Mid25.D9
