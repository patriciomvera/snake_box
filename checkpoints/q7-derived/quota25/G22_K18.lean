import G22_Start
namespace Q6TwoAxis.Mid25.D22
open Stabilizer Cert26.L.Pair25
set_option maxHeartbeats 90000000
set_option maxRecDepth 30000
def clue18j0 := refs25 240 26 0x362600470900a8890011c20003a1a004707040900800041801de0e00e30509000009c20002e1600230a003c85048204808000e0c006f06000085800044c000212000104090404040909090909040000424000208080808080804
theorem piece18j0 : Segment leftIds iso22 (grid leftK18 right1j0) clue18j0 := fromIndex treeOK (by decide +kernel)
def clue18j240 := refs25 240 19 0x20202008001a3400551f00138d0036c44008e20005515000d87000344c008e0e0001090000820200000520a00010900008204800000e08081212121208080807
theorem piece18j240 : Segment leftIds iso22 (grid leftK18 right1j240) clue18j240 := fromIndex treeOK (by decide +kernel)
def clue18j480 := refs25 235 22 0x100000370a001d828003c14010210000104000382001441400aa1a0015230016908006c2010240200070804040080214181010100400011c000089800042400020808121212121205
theorem piece18j480 : Segment leftIds iso22 (grid leftK18 right1j480) clue18j480 := fromIndex treeOK (by decide +kernel)
def clues18 := clue18j0 ++ clue18j240 ++ clue18j480
theorem piece18 : Segment leftIds iso22 (grid leftK18 rightK1) clues18 := (joinRight (joinRight piece18j0 piece18j240 rfl) piece18j480 rfl)
#print axioms piece18
end Q6TwoAxis.Mid25.D22
