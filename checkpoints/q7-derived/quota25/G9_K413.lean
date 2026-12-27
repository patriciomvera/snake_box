import G9_Start
namespace Q6TwoAxis.Mid25.D9
open Stabilizer Cert26.L.Pair25
set_option maxHeartbeats 90000000
set_option maxRecDepth 12000
def clues413 := refs25 18 3 0x50505030503030301c0002080c0c0c0c0c04
theorem piece413 : Segment leftIds iso9 (grid leftK413 rightK) clues413 := by decide +kernel
#print axioms piece413
end Q6TwoAxis.Mid25.D9
