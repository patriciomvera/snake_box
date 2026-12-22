import G22_Start
namespace Q6TwoAxis.Mid25.D22
open Stabilizer Cert26.L.Pair25
set_option maxHeartbeats 90000000
set_option maxRecDepth 30000
def clue24j0 := refs25 240 24 0x148480004b0025220002d06004388801641801ae0c001b06004a84801741c015e0c000706000d838016c181c2c1c2c0600010e000a848004410002e0c001304000e830583804000208160e0e16161616160e16160e0e0e0e0e
theorem piece24j0 : Segment leftIds iso22 (grid leftK24 right1j0) clue24j0 := fromIndex treeOK (by decide +kernel)
def clue24j240 := refs25 240 23 0x383858380c01022800495300588805800006a12009707000282001341400360c0e000028840016c2000020a000b04001c8280004102c00001504070b070b018002c24000e080e161616160e0e0e0e0e0e0a
theorem piece24j240 : Segment leftIds iso22 (grid leftK24 right1j240) clue24j240 := fromIndex treeOK (by decide +kernel)
def clue24j480 := refs25 235 23 0x4bc5c005a08013b08006e880001430001a1a00b508004d86801142800021c001907000684800dc1c006e0a006509002783000044c00360800170800048205800000a080e161616160e0e0e0e0e09
theorem piece24j480 : Segment leftIds iso22 (grid leftK24 right1j480) clue24j480 := fromIndex treeOK (by decide +kernel)
def clues24 := clue24j0 ++ clue24j240 ++ clue24j480
theorem piece24 : Segment leftIds iso22 (grid leftK24 rightK1) clues24 := (joinRight (joinRight piece24j0 piece24j240 rfl) piece24j480 rfl)
#print axioms piece24
end Q6TwoAxis.Mid25.D22
