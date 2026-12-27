import G105_Start
namespace Q6TwoAxis.Mid25.D105
open Stabilizer Cert26.L.Pair25
set_option maxHeartbeats 90000000
set_option maxRecDepth 12000
def clues195 := refs25 48 6 0x9c9cbc9c9c9cbc9c9c9cbc9c16000904000082078f868f86868f8686868f8686868e8683c0002081e1e3e1e1e04
theorem piece195 : Segment leftIds iso105 (grid leftK195 rightK) clues195 := by decide +kernel
#print axioms piece195
end Q6TwoAxis.Mid25.D105
