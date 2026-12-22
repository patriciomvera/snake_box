import G105_Start
namespace Q6TwoAxis.Mid25.D105
open Stabilizer Cert26.L.Pair25
set_option maxHeartbeats 90000000
set_option maxRecDepth 12000
def clues65 := refs25 48 7 0x12860202020f0a82020f0a8202c000a0a08080818080808180700008206060202020202018000208181818181804
theorem piece65 : Segment leftIds iso105 (grid leftK65 rightK) clues65 := by decide +kernel
#print axioms piece65
end Q6TwoAxis.Mid25.D105
