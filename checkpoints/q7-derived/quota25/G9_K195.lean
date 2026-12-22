import G9_Start
namespace Q6TwoAxis.Mid25.D9
open Stabilizer Cert26.L.Pair25
set_option maxHeartbeats 90000000
set_option maxRecDepth 12000
def clues195 := refs25 18 1 0x2020202020202020218181818181818181811
theorem piece195 : Segment leftIds iso9 (grid leftK195 rightK) clues195 := by decide +kernel
#print axioms piece195
end Q6TwoAxis.Mid25.D9
