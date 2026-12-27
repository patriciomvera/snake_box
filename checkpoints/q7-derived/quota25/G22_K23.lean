import G22_Start
namespace Q6TwoAxis.Mid25.D22
open Stabilizer Cert26.L.Pair25
set_option maxHeartbeats 90000000
set_option maxRecDepth 30000
def clue23j0 := refs25 240 24 0x820003c5400ba08014f110024838027418012e20001f09001b84001443c001e0e002704000e8680044182800006b0b000087000044c000212000104070707070702000041c0002080e0e0e141414141407
theorem piece23j0 : Segment leftIds iso22 (grid leftK23 right1j0) clue23j0 := fromIndex treeOK (by decide +kernel)
def clue23j240 := refs25 240 18 0x13244000518002087002c47c006a1200010d003187001443c001a100015110009828505050500c00020814141414140400008500004240002080e0e0e0e0e04
theorem piece23j240 : Segment leftIds iso22 (grid leftK23 right1j240) clue23j240 := fromIndex treeOK (by decide +kernel)
def clue23j480 := refs25 235 18 0x28281c1c060053140028850034c28006a12003519002c858014424006e38000511070a0a01000041028282828280800011d00008980004240002080e0e0e0e0e04
theorem piece23j480 : Segment leftIds iso22 (grid leftK23 right1j480) clue23j480 := fromIndex treeOK (by decide +kernel)
def clues23 := clue23j0 ++ clue23j240 ++ clue23j480
theorem piece23 : Segment leftIds iso22 (grid leftK23 rightK1) clues23 := (joinRight (joinRight piece23j0 piece23j240 rfl) piece23j480 rfl)
#print axioms piece23
end Q6TwoAxis.Mid25.D22
