import G9_Start
namespace Q6TwoAxis.Mid25.D9
open Stabilizer Cert26.L.Pair25
set_option maxHeartbeats 90000000
set_option maxRecDepth 12000
def clues144 := refs25 18 1 0x1212280a0a20120a0a102a100a0a20200a0a11
theorem piece144 : Segment leftIds iso9 (grid leftK144 rightK) clues144 := by decide +kernel
#print axioms piece144
end Q6TwoAxis.Mid25.D9
