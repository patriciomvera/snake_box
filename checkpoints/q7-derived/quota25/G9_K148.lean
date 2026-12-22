import G9_Start
namespace Q6TwoAxis.Mid25.D9
open Stabilizer Cert26.L.Pair25
set_option maxHeartbeats 90000000
set_option maxRecDepth 12000
def clues148 := refs25 18 1 0x10101010101010101002220808020218180211
theorem piece148 : Segment leftIds iso9 (grid leftK148 rightK) clues148 := by decide +kernel
#print axioms piece148
end Q6TwoAxis.Mid25.D9
