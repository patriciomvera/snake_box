import F044Start
namespace C24Bank.F044
open C24 SnakePairProgram C3Affine
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v0 : State × Nat := (⟨54,1082481378240765952,63050396128526539,6⟩,1081355478333923328)
theorem scan0 : (Fast.scan 12 v0.1 v0.2).all values.contains = true := by decide +kernel
def v1 : State × Nat := (⟨51,1082481378240765952,47287797432729803,6⟩,504894726030499840)
theorem scan1 : (Fast.scan 12 v1.1 v1.2).all values.contains = true := by decide +kernel
def v2 : State × Nat := (⟨63,1082481378240765952,9268408034473820363,6⟩,505879888448987136)
theorem scan2 : (Fast.scan 12 v2.1 v2.2).all values.contains = true := by decide +kernel
def v3 : State × Nat := (⟨48,10179471150552457216,9851625530212555,6⟩,10106287656607686656)
theorem scan3 : (Fast.scan 12 v3.1 v3.2).all values.contains = true := by decide +kernel
def v4 : State × Nat := (⟨51,10179471150552457216,11821950367187147,6⟩,9601884498342191104)
theorem scan4 : (Fast.scan 12 v4.1 v4.2).all values.contains = true := by decide +kernel
def v5 : State × Nat := (⟨57,10179471150552457216,153685338629357771,6⟩,9530950605154295808)
theorem scan5 : (Fast.scan 12 v5.1 v5.2).all values.contains = true := by decide +kernel
def v6 : State × Nat := (⟨63,958597204115988480,11538222246668550347,6⟩,381995714324209664)
theorem scan6 : (Fast.scan 12 v6.1 v6.2).all values.contains = true := by decide +kernel
def v7 : State × Nat := (⟨57,958597204115988480,2458965397889630411,6⟩,310076658717827072)
theorem scan7 : (Fast.scan 12 v7.1 v7.2).all values.contains = true := by decide +kernel
def v8 : State × Nat := (⟨45,958597204115988480,2314885394185863371,6⟩,958436675418324992)
theorem scan8 : (Fast.scan 12 v8.1 v8.2).all values.contains = true := by decide +kernel
def v9 : State × Nat := (⟨36,10326084360327143424,9007406758510795,6⟩,10326066768141099008)
theorem scan9 : (Fast.scan 12 v9.1 v9.2).all values.contains = true := by decide +kernel
end C24Bank.F044
