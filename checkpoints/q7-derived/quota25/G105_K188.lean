import G105_Start
namespace Q6TwoAxis.Mid25.D105
open Stabilizer Cert26.L.Pair25
set_option maxHeartbeats 90000000
set_option maxRecDepth 12000
def clues188 := refs25 48 5 0x282a08080808082a0808082a080c0001820282020a020a0202020a020202028a028282828480006080a0a0a2a0a2a05
theorem piece188 : Segment leftIds iso105 (grid leftK188 rightK) clues188 := by decide +kernel
#print axioms piece188
end Q6TwoAxis.Mid25.D105
