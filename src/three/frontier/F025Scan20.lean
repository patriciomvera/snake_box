import F025Start
namespace C24Bank.F025
open C24 SnakePairProgram C3Affine
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v20 : State × Nat := (⟨20,9289424323903234048,1513209475133097163,6⟩,9289424323901136896)
theorem scan20 : (Fast.scan 12 v20.1 v20.2).all values.contains = true := by decide +kernel
def v21 : State × Nat := (⟨51,11583462977087479808,363384195000583371,6⟩,11547434180068515840)
theorem scan21 : (Fast.scan 12 v21.1 v21.2).all values.contains = true := by decide +kernel
def v22 : State × Nat := (⟨53,11583462977087479808,370139594441639115,6⟩,9241591033413771264)
theorem scan22 : (Fast.scan 12 v22.1 v22.2).all values.contains = true := by decide +kernel
def v23 : State × Nat := (⟨53,11567700309671157760,374080244115588299,6⟩,9225828365997449216)
theorem scan23 : (Fast.scan 12 v23.1 v23.2).all values.contains = true := by decide +kernel
def v24 : State × Nat := (⟨54,11567700309671157760,383087443370329291,6⟩,11531671512652193792)
theorem scan24 : (Fast.scan 12 v24.1 v24.2).all values.contains = true := by decide +kernel
def v25 : State × Nat := (⟨36,11567700309671157760,365073113580324043,6⟩,11567682580046159872)
theorem scan25 : (Fast.scan 12 v25.1 v25.2).all values.contains = true := by decide +kernel
def v26 : State × Nat := (⟨20,11567700309671157760,365073044861895883,6⟩,11567700309400625152)
theorem scan26 : (Fast.scan 12 v26.1 v26.2).all values.contains = true := by decide +kernel
def v27 : State × Nat := (⟨43,11599724754062286848,360300064884671691,6⟩,11599584016573931520)
theorem scan27 : (Fast.scan 12 v27.1 v27.2).all values.contains = true := by decide +kernel
def v28 : State × Nat := (⟨45,11599724754062286848,360326453163738315,6⟩,9293740869921275904)
theorem scan28 : (Fast.scan 12 v28.1 v28.2).all values.contains = true := by decide +kernel
def v29 : State × Nat := (⟨45,11599733481435832320,360341846326527179,6⟩,9293749597294821376)
theorem scan29 : (Fast.scan 12 v29.1 v29.2).all values.contains = true := by decide +kernel
end C24Bank.F025
