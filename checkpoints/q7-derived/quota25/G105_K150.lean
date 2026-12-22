import G105_Start
namespace Q6TwoAxis.Mid25.D105
open Stabilizer Cert26.L.Pair25
set_option maxHeartbeats 90000000
set_option maxRecDepth 12000
def clues150 := refs25 48 5 0x5858010000820296161616160140006085a4a4a4a5a4a4a4a5a4a4a4a3a0a0a2a1a4a0a0a1a4a0a0a0a0a0a2a0a2a1d
theorem piece150 : Segment leftIds iso105 (grid leftK150 rightK) clues150 := by decide +kernel
#print axioms piece150
end Q6TwoAxis.Mid25.D105
