import G9_Start
namespace Q6TwoAxis.Mid25.D9
open Stabilizer Cert26.L.Pair25
set_option maxHeartbeats 90000000
set_option maxRecDepth 12000
def clues377 := refs25 18 3 0x48000002081412281214282e12121212120b
theorem piece377 : Segment leftIds iso9 (grid leftK377 rightK) clues377 := by decide +kernel
#print axioms piece377
end Q6TwoAxis.Mid25.D9
