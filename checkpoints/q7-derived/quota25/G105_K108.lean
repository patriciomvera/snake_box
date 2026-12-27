import G105_Start
namespace Q6TwoAxis.Mid25.D105
open Stabilizer Cert26.L.Pair25
set_option maxHeartbeats 90000000
set_option maxRecDepth 12000
def clues108 := refs25 48 6 0x2e1632323212121212321212123212120d000082078f8c8c8c8c8c8180002081e1e3e1e1e04
theorem piece108 : Segment leftIds iso105 (grid leftK108 rightK) clues108 := by decide +kernel
#print axioms piece108
end Q6TwoAxis.Mid25.D105
