import F232Start
namespace C24Bank.F232
open C24 SnakePairProgram C3Affine
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v0 : State × Nat := (⟨54,5385037915644493824,18014401550647435,6⟩,732819225692864512)
theorem scan0 : (Fast.scan 12 v0.1 v0.2).all values.contains = true := by decide +kernel
def v1 : State × Nat := (⟨51,5382504623674228736,3377702757499019,6⟩,4769452124398419968)
theorem scan1 : (Fast.scan 12 v1.1 v1.2).all values.contains = true := by decide +kernel
def v2 : State × Nat := (⟨48,5382504623674228736,1407377920524427,6⟩,5377438074093436928)
theorem scan2 : (Fast.scan 12 v2.1 v2.2).all values.contains = true := by decide +kernel
def v3 : State × Nat := (⟨54,5382504623674228736,19140301453295755,6⟩,730285933722599424)
theorem scan3 : (Fast.scan 12 v3.1 v3.2).all values.contains = true := by decide +kernel
def v4 : State × Nat := (⟨34,5382504623674228736,1125920123682955,6⟩,5382499950749810688)
theorem scan4 : (Fast.scan 12 v4.1 v4.2).all values.contains = true := by decide +kernel
def v5 : State × Nat := (⟨43,5404093534489804800,13197176243339,6⟩,4827630583163125760)
theorem scan5 : (Fast.scan 12 v5.1 v5.2).all values.contains = true := by decide +kernel
def v6 : State × Nat := (⟨40,5404093534489804800,5500594848907,6⟩,5404073743280504832)
theorem scan6 : (Fast.scan 12 v6.1 v6.2).all values.contains = true := by decide +kernel
def v7 : State × Nat := (⟨46,5404093534489804800,74769827398795,6⟩,792389648998465536)
theorem scan7 : (Fast.scan 12 v7.1 v7.2).all values.contains = true := by decide +kernel
def v8 : State × Nat := (⟨34,5404093534489804800,4418263090315,6⟩,5402967359705055232)
theorem scan8 : (Fast.scan 12 v8.1 v8.2).all values.contains = true := by decide +kernel
def v9 : State × Nat := (⟨57,68525361398284288,1008806319567700107,6⟩,67960212421607424)
theorem scan9 : (Fast.scan 12 v9.1 v9.2).all values.contains = true := by decide +kernel
end C24Bank.F232
