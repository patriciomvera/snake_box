import G22_Start
namespace Q6TwoAxis.Mid25.D22
open Stabilizer Cert26.L.Pair25
set_option maxHeartbeats 90000000
set_option maxRecDepth 30000
def clue20j0 := refs25 240 23 0x22c28004e0c005d220094880044c1c00720e00c70a0060850002418007a24007f08004483000041800b60c0069090010840001c1000521600070809090909090909030003c1400160a120a0a0a120a0a120a0a0a0a0b
theorem piece20j0 : Segment leftIds iso22 (grid leftK20 right1j0) clue20j0 := fromIndex treeOK (by decide +kernel)
def clue20j240 := refs25 240 26 0x21a2a00c10a007a8c801fc20016a0c000106002d830027450009a14004b08003a83001b41c00720c00070700208800004280032101200001082000241000220c000704090909090180004140002080a0a0a0a0a04
theorem piece20j240 : Segment leftIds iso22 (grid leftK20 right1j240) clue20j240 := fromIndex treeOK (by decide +kernel)
def clue20j480 := refs25 235 27 0x280001ba2600db09002183001e44402160c001f09003f8d8022c24002e24009908001984800041c00660c000505001882801041c00520a00310500098204828040002080a0000028204828282828482818000a0a0a12121212120a0a07
theorem piece20j480 : Segment leftIds iso22 (grid leftK20 right1j480) clue20j480 := fromIndex treeOK (by decide +kernel)
def clues20 := clue20j0 ++ clue20j240 ++ clue20j480
theorem piece20 : Segment leftIds iso22 (grid leftK20 rightK1) clues20 := (joinRight (joinRight piece20j0 piece20j240 rfl) piece20j480 rfl)
#print axioms piece20
end Q6TwoAxis.Mid25.D22
