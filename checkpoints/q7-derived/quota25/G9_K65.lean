import G9_Start
namespace Q6TwoAxis.Mid25.D9
open Stabilizer Cert26.L.Pair25
set_option maxHeartbeats 90000000
set_option maxRecDepth 12000
def clues65 := refs25 18 1 0x1212121212121212121e1e1e1e1e1e1e1e1e11
theorem piece65 : Segment leftIds iso9 (grid leftK65 rightK) clues65 := by decide +kernel
#print axioms piece65
end Q6TwoAxis.Mid25.D9
