import G22_Start
namespace Q6TwoAxis.Mid25.D22
open Stabilizer Cert26.L.Pair25
set_option maxHeartbeats 90000000
set_option maxRecDepth 30000
def clue7j0 := refs25 240 24 0x148480004b0025220002d06004388801641801ae0c001b06004a84801741c015e0c000706000d838016c181c2c1c2c0600010e000a848004410002e0c001304000e830583804000208160e0e16161616160e16160e0e0e0e0e
theorem piece7j0 : Segment leftIds iso22 (grid leftK7 right1j0) clue7j0 := fromIndex treeOK (by decide +kernel)
def clue7j240 := refs25 240 23 0x383858380c01022800495300588805800006a12009707000282001341400360c0e000028840016c2000020a000b04001c8280004102c00001504070b070b018002c24000e080e161616160e0e0e0e0e0e0a
theorem piece7j240 : Segment leftIds iso22 (grid leftK7 right1j240) clue7j240 := fromIndex treeOK (by decide +kernel)
def clue7j480 := refs25 235 23 0x4bc5c005a08013b08006e880001430001a1a00b508004d86801142800021c001907000684800dc1c006e0a006509002783000044c00360800170800048205800000a080e161616160e0e0e0e0e09
theorem piece7j480 : Segment leftIds iso22 (grid leftK7 right1j480) clue7j480 := fromIndex treeOK (by decide +kernel)
def clues7 := clue7j0 ++ clue7j240 ++ clue7j480
theorem piece7 : Segment leftIds iso22 (grid leftK7 rightK1) clues7 := (joinRight (joinRight piece7j0 piece7j240 rfl) piece7j480 rfl)
#print axioms piece7
end Q6TwoAxis.Mid25.D22
