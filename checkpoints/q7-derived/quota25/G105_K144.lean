import G105_Start
namespace Q6TwoAxis.Mid25.D105
open Stabilizer Cert26.L.Pair25
set_option maxHeartbeats 90000000
set_option maxRecDepth 12000
def clues144 := refs25 48 1 0x62606060e0e0e2e06060626240404040c0c2c0c04042404060606240e2c0e0e06240606040426042e0c0c0c260404042f
theorem piece144 : Segment leftIds iso105 (grid leftK144 rightK) clues144 := by decide +kernel
#print axioms piece144
end Q6TwoAxis.Mid25.D105
