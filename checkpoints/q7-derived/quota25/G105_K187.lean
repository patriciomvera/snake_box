import G105_Start
namespace Q6TwoAxis.Mid25.D105
open Stabilizer Cert26.L.Pair25
set_option maxHeartbeats 90000000
set_option maxRecDepth 12000
def clues187 := refs25 48 3 0xe8e868686868e8686868e86869692929296929292969292928682828286828282868282828900006083a3a3a5a3a5a05
theorem piece187 : Segment leftIds iso105 (grid leftK187 rightK) clues187 := by decide +kernel
#print axioms piece187
end Q6TwoAxis.Mid25.D105
