import G105_Start
namespace Q6TwoAxis.Mid25.D105
open Stabilizer Cert26.L.Pair25
set_option maxHeartbeats 90000000
set_option maxRecDepth 12000
def clues176 := refs25 48 7 0x17978383878383838783838387838340002084e4e4e5e5e5e5e5e070000821393804000a0a4e4e5e4e4e4e5e4e07
theorem piece176 : Segment leftIds iso105 (grid leftK176 rightK) clues176 := by decide +kernel
#print axioms piece176
end Q6TwoAxis.Mid25.D105
