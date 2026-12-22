import G32790_Start
namespace Q6TwoAxis.Mid25.D32790
open Stabilizer Cert26.L.Pair25
set_option maxHeartbeats 90000000
set_option maxRecDepth 12000
def clues1 := refs25 320 27 0x18c5400061801030a001486800e45001965c00510700148a802949400aa10004b0c0042850002c14006e14004d06040200800b4100002120001040003828000c10100808080600010504040202018000424000208080808080804
theorem piece1 : Segment leftIds iso32790 (grid leftK1 rightK) clues1 := by decide +kernel
#print axioms piece1
end Q6TwoAxis.Mid25.D32790
