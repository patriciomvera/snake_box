import Transfer
import Orbit001247
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096
namespace Census
theorem entry0_36_40_48 (B : Nat → Prop) : Batch.Excluded [0, 36, 40, 48] B := by
  intro p a b c d e len ord sh hb hc hd _ eq
  exact Q7.Orbit001247.ordered_excluded p a b c d e len ord sh hb hc hd eq
#print axioms entry0_36_40_48
