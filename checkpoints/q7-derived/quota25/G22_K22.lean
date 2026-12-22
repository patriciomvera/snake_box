import G22_Start
namespace Q6TwoAxis.Mid25.D22
open Stabilizer Cert26.L.Pair25
set_option maxHeartbeats 90000000
set_option maxRecDepth 30000
def clue22j0 := refs25 240 26 0x362400c50a00a889800fc30003608003d050019840013c2c003a18002d07060b008000414014216007b0900418205800001608006f06000085800044c0002120001040b0606060b0b0b0b0b04000041c00020816160c0c0c0c0c06
theorem piece22j0 : Segment leftIds iso22 (grid leftK22 right1j0) clue22j0 := fromIndex treeOK (by decide +kernel)
def clue22j240 := refs25 240 24 0x82000047000ba38003313006a8680174242c00006308000086800ac38004a12004b050015830000414005a0a0057070000820001c10007e080c0c0c0c0c0400008480004240002080c161616161605
theorem piece22j240 : Segment leftIds iso22 (grid leftK22 right1j240) clue22j240 := fromIndex treeOK (by decide +kernel)
def clue22j480 := refs25 235 21 0xbf040022898010c2400021000510800268c8000424009212005905001c8d800741c00320e001104060000214181818180400011c00008980004240002080c161616161605
theorem piece22j480 : Segment leftIds iso22 (grid leftK22 right1j480) clue22j480 := fromIndex treeOK (by decide +kernel)
def clues22 := clue22j0 ++ clue22j240 ++ clue22j480
theorem piece22 : Segment leftIds iso22 (grid leftK22 rightK1) clues22 := (joinRight (joinRight piece22j0 piece22j240 rfl) piece22j480 rfl)
#print axioms piece22
end Q6TwoAxis.Mid25.D22
