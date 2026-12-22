import G9_Start
namespace Q6TwoAxis.Mid25.D9
open Stabilizer Cert26.L.Pair25
set_option maxHeartbeats 90000000
set_option maxRecDepth 12000
def clues352 := refs25 18 3 0x41400020a12122012122005
theorem piece352 : Segment leftIds iso9 (grid leftK352 rightK) clues352 := by decide +kernel
#print axioms piece352
end Q6TwoAxis.Mid25.D9
