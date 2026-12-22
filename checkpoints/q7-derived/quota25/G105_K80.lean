import G105_Start
namespace Q6TwoAxis.Mid25.D105
open Stabilizer Cert26.L.Pair25
set_option maxHeartbeats 90000000
set_option maxRecDepth 12000
def clues80 := refs25 48 6 0x58181818181858181818581816000705000082070e040e04040e0e0e0e040404040d0380002081c1c381c1c04
theorem piece80 : Segment leftIds iso105 (grid leftK80 rightK) clues80 := by decide +kernel
#print axioms piece80
end Q6TwoAxis.Mid25.D105
