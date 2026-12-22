import G9_Start
namespace Q6TwoAxis.Mid25.D9
open Stabilizer Cert26.L.Pair25
set_option maxHeartbeats 90000000
set_option maxRecDepth 12000
def clues406 := refs25 18 1 0x101210080a08080a0802020202020202020211
theorem piece406 : Segment leftIds iso9 (grid leftK406 rightK) clues406 := by decide +kernel
#print axioms piece406
end Q6TwoAxis.Mid25.D9
