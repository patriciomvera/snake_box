import F024Start
namespace C24Bank.F024
open C24 SnakePairProgram C3Affine
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v0 : State × Nat := (⟨60,58987925075927040,4467570830418658507,6⟩,54466732994076672)
theorem scan0 : (Fast.scan 12 v0.1 v0.2).all values.contains = true := by decide +kernel
def v1 : State × Nat := (⟨53,58987925075927040,3323656525066552523,6⟩,18455390988541952)
theorem scan1 : (Fast.scan 12 v1.1 v1.2).all values.contains = true := by decide +kernel
def v2 : State × Nat := (⟨45,58987925075927040,3314684510183900363,6⟩,58829457962565632)
theorem scan2 : (Fast.scan 12 v2.1 v2.2).all values.contains = true := by decide +kernel
def v3 : State × Nat := (⟨29,58987925075927040,3314649326348682443,6⟩,58987922657902592)
theorem scan3 : (Fast.scan 12 v3.1 v3.2).all values.contains = true := by decide +kernel
def v4 : State × Nat := (⟨48,1211663139615023104,1009650741528249547,6⟩,1207159539987652608)
theorem scan4 : (Fast.scan 12 v4.1 v4.2).all values.contains = true := by decide +kernel
def v5 : State × Nat := (⟨53,1211663139615023104,1018376465806279883,6⟩,1171130605527638016)
theorem scan5 : (Fast.scan 12 v5.1 v5.2).all values.contains = true := by decide +kernel
def v6 : State × Nat := (⟨40,1220915529962758144,1008809615133000907,6⟩,1220897937776713728)
theorem scan6 : (Fast.scan 12 v6.1 v6.2).all values.contains = true := by decide +kernel
def v7 : State × Nat := (⟨45,1220915529962758144,1008843699993461963,6⟩,1220757062849396736)
theorem scan7 : (Fast.scan 12 v7.1 v7.2).all values.contains = true := by decide +kernel
def v8 : State × Nat := (⟨29,1220951813309603840,1008806317168542923,6⟩,1220951810891579392)
theorem scan8 : (Fast.scan 12 v8.1 v8.2).all values.contains = true := by decide +kernel
def v9 : State × Nat := (⟨60,23383537431355392,13546827679197578443,6⟩,18862345349505024)
theorem scan9 : (Fast.scan 12 v9.1 v9.2).all values.contains = true := by decide +kernel
end C24Bank.F024
