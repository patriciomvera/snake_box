import G9_Start
namespace Q6TwoAxis.Mid25.D9
open Stabilizer Cert26.L.Pair25
set_option maxHeartbeats 90000000
set_option maxRecDepth 12000
def clues10 := refs25 18 1 0x20000020200000002021802020218180211
theorem piece10 : Segment leftIds iso9 (grid leftK10 rightK) clues10 := by decide +kernel
#print axioms piece10
end Q6TwoAxis.Mid25.D9
