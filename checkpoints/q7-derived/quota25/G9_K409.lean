import G9_Start
namespace Q6TwoAxis.Mid25.D9
open Stabilizer Cert26.L.Pair25
set_option maxHeartbeats 90000000
set_option maxRecDepth 12000
def clues409 := refs25 18 1 0xc0c0c0c0c0c0c0c0c000a0808020200000011
theorem piece409 : Segment leftIds iso9 (grid leftK409 rightK) clues409 := by decide +kernel
#print axioms piece409
end Q6TwoAxis.Mid25.D9
