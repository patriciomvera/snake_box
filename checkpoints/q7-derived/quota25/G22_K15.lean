import G22_Start
namespace Q6TwoAxis.Mid25.D22
open Stabilizer Cert26.L.Pair25
set_option maxHeartbeats 90000000
set_option maxRecDepth 30000
def clue15j0 := refs25 240 17 0x10400078a802244800662400230600678d0005c20011e3600451b000086800044c00021200010401020101010101030000418000208040202040404040407
theorem piece15j0 : Segment leftIds iso22 (grid leftK15 right1j0) clue15j0 := fromIndex treeOK (by decide +kernel)
def clue15j240 := refs25 240 18 0x20a00031a00308d0012420011a2a00970e002189000844c001e0e00290d00008d8101010100c0002080404040404040000850000424000208020202020204
theorem piece15j240 : Segment leftIds iso22 (grid leftK15 right1j240) clue15j240 := fromIndex treeOK (by decide +kernel)
def clue15j480 := refs25 235 13 0x790d000b88001045400924600010900008200024cc0808080808040404081000011d0000898000424000208020202020204
theorem piece15j480 : Segment leftIds iso22 (grid leftK15 right1j480) clue15j480 := fromIndex treeOK (by decide +kernel)
def clues15 := clue15j0 ++ clue15j240 ++ clue15j480
theorem piece15 : Segment leftIds iso22 (grid leftK15 rightK1) clues15 := (joinRight (joinRight piece15j0 piece15j240 rfl) piece15j480 rfl)
#print axioms piece15
end Q6TwoAxis.Mid25.D22
