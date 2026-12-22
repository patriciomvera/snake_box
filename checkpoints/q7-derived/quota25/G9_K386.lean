import G9_Start
namespace Q6TwoAxis.Mid25.D9
open Stabilizer Cert26.L.Pair25
set_option maxHeartbeats 90000000
set_option maxRecDepth 12000
def clues386 := refs25 18 1 0x1212280a0a20120a0a12121212121212121211
theorem piece386 : Segment leftIds iso9 (grid leftK386 rightK) clues386 := by decide +kernel
#print axioms piece386
end Q6TwoAxis.Mid25.D9
