import G9_Start
namespace Q6TwoAxis.Mid25.D9
open Stabilizer Cert26.L.Pair25
set_option maxHeartbeats 90000000
set_option maxRecDepth 12000
def clues493 := refs25 18 3 0x50585030383830301c0002080c0c0c0c0c04
theorem piece493 : Segment leftIds iso9 (grid leftK493 rightK) clues493 := by decide +kernel
#print axioms piece493
end Q6TwoAxis.Mid25.D9
