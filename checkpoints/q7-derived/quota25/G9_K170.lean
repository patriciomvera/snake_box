import G9_Start
namespace Q6TwoAxis.Mid25.D9
open Stabilizer Cert26.L.Pair25
set_option maxHeartbeats 90000000
set_option maxRecDepth 12000
def clues170 := refs25 18 1 0x20a200a0202180a0202220808020218180211
theorem piece170 : Segment leftIds iso9 (grid leftK170 rightK) clues170 := by decide +kernel
#print axioms piece170
end Q6TwoAxis.Mid25.D9
