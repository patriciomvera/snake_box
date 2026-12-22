import G9_Start
namespace Q6TwoAxis.Mid25.D9
open Stabilizer Cert26.L.Pair25
set_option maxHeartbeats 90000000
set_option maxRecDepth 12000
def clues147 := refs25 18 2 0x2100a0a200a0a20200a0a08
theorem piece147 : Segment leftIds iso9 (grid leftK147 rightK) clues147 := by decide +kernel
#print axioms piece147
end Q6TwoAxis.Mid25.D9
