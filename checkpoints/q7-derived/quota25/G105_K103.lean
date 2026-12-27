import G105_Start
namespace Q6TwoAxis.Mid25.D105
open Stabilizer Cert26.L.Pair25
set_option maxHeartbeats 90000000
set_option maxRecDepth 12000
def clues103 := refs25 48 3 0x11941191919411919194024000a0a3a1a1a1a1a3a1a1a1a3a1a1a28482828482828284828282846465646464656461f
theorem piece103 : Segment leftIds iso105 (grid leftK103 rightK) clues103 := by decide +kernel
#print axioms piece103
end Q6TwoAxis.Mid25.D105
