import G9_Start
namespace Q6TwoAxis.Mid25.D9
open Stabilizer Cert26.L.Pair25
set_option maxHeartbeats 90000000
set_option maxRecDepth 12000
def clues433 := refs25 18 1 0x28282820282020202010101008100808080811
theorem piece433 : Segment leftIds iso9 (grid leftK433 rightK) clues433 := by decide +kernel
#print axioms piece433
end Q6TwoAxis.Mid25.D9
