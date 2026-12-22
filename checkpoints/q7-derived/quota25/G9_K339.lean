import G9_Start
namespace Q6TwoAxis.Mid25.D9
open Stabilizer Cert26.L.Pair25
set_option maxHeartbeats 90000000
set_option maxRecDepth 12000
def clues339 := refs25 18 1 0x2c2c2c2c2c2c2c2c2c0a0a200a0a20200a0a11
theorem piece339 : Segment leftIds iso9 (grid leftK339 rightK) clues339 := by decide +kernel
#print axioms piece339
end Q6TwoAxis.Mid25.D9
