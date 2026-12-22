import G9_Start
namespace Q6TwoAxis.Mid25.D9
open Stabilizer Cert26.L.Pair25
set_option maxHeartbeats 90000000
set_option maxRecDepth 12000
def clues279 := refs25 18 1 0x14141414141414141408220808220808220811
theorem piece279 : Segment leftIds iso9 (grid leftK279 rightK) clues279 := by decide +kernel
#print axioms piece279
end Q6TwoAxis.Mid25.D9
