import G129_Start
namespace Q6TwoAxis.Mid25.D129
open Stabilizer Cert26.L.Pair25
set_option maxHeartbeats 90000000
set_option maxRecDepth 12000
def clues52 := refs25 105 5 0x12221e1e1e2e1e2e1e1a2a1a1a1a1a2a1e2e1e1a1a2a1a02020a2206161e0602121a02220005820082888a080809898b88888a8585858985858984848884848488864001608020228280616060212020a200a200e0e1e0a0a1a06060e0606060e02020a02020a0221
theorem piece52 : Segment leftIds iso129 (grid leftK52 rightK) clues52 := by decide +kernel
#print axioms piece52
end Q6TwoAxis.Mid25.D129
