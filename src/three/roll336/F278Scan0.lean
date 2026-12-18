import F278Start
namespace C24Bank.F278
open C24 SnakePairProgram C3Affine
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v0 : State × Nat := (⟨54,2358261624780100608,4989988389458575499,6⟩,2317728953251664896)
theorem scan0 : (Fast.scan 12 v0.1 v0.2).all values.contains = true := by decide +kernel
def v1 : State × Nat := (⟨46,2358261624780100608,4972044359693271179,6⟩,2358243757716149248)
theorem scan1 : (Fast.scan 12 v1.1 v1.2).all values.contains = true := by decide +kernel
def v2 : State × Nat := (⟨51,2356080176530461696,363665672242233483,6⟩,2319488429558076416)
theorem scan2 : (Fast.scan 12 v2.1 v2.2).all values.contains = true := by decide +kernel
def v3 : State × Nat := (⟨54,2356080176530461696,379428270938030219,6⟩,2315547505002025984)
theorem scan3 : (Fast.scan 12 v3.1 v3.2).all values.contains = true := by decide +kernel
def v4 : State × Nat := (⟨34,2356080176530461696,361413889608417419,6⟩,2356079901652554752)
theorem scan4 : (Fast.scan 12 v4.1 v4.2).all values.contains = true := by decide +kernel
def v5 : State × Nat := (⟨18,2356080176530461696,361413872428810379,6⟩,2356080176526267392)
theorem scan5 : (Fast.scan 12 v5.1 v5.2).all values.contains = true := by decide +kernel
def v6 : State × Nat := (⟨43,2376267210016690176,360301166661238923,6⟩,2376265010993434624)
theorem scan6 : (Fast.scan 12 v6.1 v6.2).all values.contains = true := by decide +kernel
def v7 : State × Nat := (⟨46,2376267210016690176,360362739312394379,6⟩,2376249342952738816)
theorem scan7 : (Fast.scan 12 v7.1 v7.2).all values.contains = true := by decide +kernel
def v8 : State × Nat := (⟨34,2376267210016690176,360292387748085899,6⟩,2376266935138783232)
theorem scan8 : (Fast.scan 12 v8.1 v8.2).all values.contains = true := by decide +kernel
def v9 : State × Nat := (⟨10,2376267210016690176,360292370568217739,6⟩,2376267210016690176)
theorem scan9 : (Fast.scan 12 v9.1 v9.2).all values.contains = true := by decide +kernel
end C24Bank.F278
