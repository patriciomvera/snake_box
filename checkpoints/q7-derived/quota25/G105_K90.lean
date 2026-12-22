import G105_Start
namespace Q6TwoAxis.Mid25.D105
open Stabilizer Cert26.L.Pair25
set_option maxHeartbeats 90000000
set_option maxRecDepth 12000
def clues90 := refs25 48 7 0x7424002a0c000b0500078210100a100a0a0a0a0a0a024000208404040404004
theorem piece90 : Segment leftIds iso105 (grid leftK90 rightK) clues90 := by decide +kernel
#print axioms piece90
end Q6TwoAxis.Mid25.D105
