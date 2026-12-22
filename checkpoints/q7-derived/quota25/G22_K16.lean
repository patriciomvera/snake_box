import G22_Start
namespace Q6TwoAxis.Mid25.D22
open Stabilizer Cert26.L.Pair25
set_option maxHeartbeats 90000000
set_option maxRecDepth 30000
def clue16j0 := refs25 240 25 0x7709005883800a420014636012d0e005f89802cc2800020c000907001284801cc40001e1a00190c001d828180804006e1e004105000082018181818181000120e02060100018301800000a080206020202020206
theorem piece16j0 : Segment leftIds iso22 (grid leftK16 right1j0) clue16j0 := fromIndex treeOK (by decide +kernel)
def clue16j240 := refs25 240 24 0x6487002cc2800020c000907001284802042401023600270a001a858019c44007a0a0206010000850006424003a1a02060100018200818040012160001140303030303020000424000208020202020204
theorem piece16j240 : Segment leftIds iso22 (grid leftK16 right1j240) clue16j240 := fromIndex treeOK (by decide +kernel)
def clue16j480 := refs25 235 19 0x3e43c00ba2000011400068b803745000921200270a003f848000488005a08002913000282000041800560a06020100008200808080808100002080202060202060606060609
theorem piece16j480 : Segment leftIds iso22 (grid leftK16 right1j480) clue16j480 := fromIndex treeOK (by decide +kernel)
def clues16 := clue16j0 ++ clue16j240 ++ clue16j480
theorem piece16 : Segment leftIds iso22 (grid leftK16 rightK1) clues16 := (joinRight (joinRight piece16j0 piece16j240 rfl) piece16j480 rfl)
#print axioms piece16
end Q6TwoAxis.Mid25.D22
