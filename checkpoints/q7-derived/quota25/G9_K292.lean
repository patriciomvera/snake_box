import G9_Start
namespace Q6TwoAxis.Mid25.D9
open Stabilizer Cert26.L.Pair25
set_option maxHeartbeats 90000000
set_option maxRecDepth 12000
def clues292 := refs25 18 2 0x2102a2a08080808082a0808
theorem piece292 : Segment leftIds iso9 (grid leftK292 rightK) clues292 := by decide +kernel
#print axioms piece292
end Q6TwoAxis.Mid25.D9
