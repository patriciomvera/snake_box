import G105_Start
namespace Q6TwoAxis.Mid25.D105
open Stabilizer Cert26.L.Pair25
set_option maxHeartbeats 90000000
set_option maxRecDepth 12000
def clues125 := refs25 48 7 0x16968040002082a0808082a085a5a5a5a5a0a001182080a80400060808082008080808082020202002200202020211
theorem piece125 : Segment leftIds iso105 (grid leftK125 rightK) clues125 := by decide +kernel
#print axioms piece125
end Q6TwoAxis.Mid25.D105
