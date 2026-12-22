import G22_Start
namespace Q6TwoAxis.Mid25.D22
open Stabilizer Cert26.L.Pair25
set_option maxHeartbeats 90000000
set_option maxRecDepth 30000
def clue13j0 := refs25 240 21 0x9111001484002a46001ce1400010c000085804042c00021e0001090039880000450004e140041050014890000410080808080808000d0500028300000100000001018000208000000000004
theorem piece13j0 : Segment leftIds iso22 (grid leftK13 right1j0) clue13j0 := fromIndex treeOK (by decide +kernel)
def clue13j240 := refs25 240 20 0x9c8c000043c00021200810900408d801ac44008a14003b0b001e828001004000214000b1002020202020200014100800000008080001120000898000424000208000000000004
theorem piece13j240 : Segment leftIds iso22 (grid leftK13 right1j240) clue13j240 := fromIndex treeOK (by decide +kernel)
def clue13j480 := refs25 235 21 0x200008500354340800000127000089800042400921200270a003f848000488005a08002913000282000041800560a04000100008200000000000100002080000040000040404040409
theorem piece13j480 : Segment leftIds iso22 (grid leftK13 right1j480) clue13j480 := fromIndex treeOK (by decide +kernel)
def clues13 := clue13j0 ++ clue13j240 ++ clue13j480
theorem piece13 : Segment leftIds iso22 (grid leftK13 rightK1) clues13 := (joinRight (joinRight piece13j0 piece13j240 rfl) piece13j480 rfl)
#print axioms piece13
end Q6TwoAxis.Mid25.D22
