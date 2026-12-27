import G105_Start
namespace Q6TwoAxis.Mid25.D105
open Stabilizer Cert26.L.Pair25
set_option maxHeartbeats 90000000
set_option maxRecDepth 12000
def clues134 := refs25 48 3 0x78d87878787878d8d8d8d848d84848d8484848d84848485800060a1240020236020220360202201e1e1e3a1e1e3a12
theorem piece134 : Segment leftIds iso105 (grid leftK134 rightK) clues134 := by decide +kernel
#print axioms piece134
end Q6TwoAxis.Mid25.D105
