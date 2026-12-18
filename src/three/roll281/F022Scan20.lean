import F022Start
namespace C24Bank.F022
open C24 SnakePairProgram C3Affine
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v20 : State × Nat := (⟨20,9839989310133116928,1229482698357097675,6⟩,9839989310131019776)
theorem scan20 : (Fast.scan 12 v20.1 v20.2).all values.contains = true := by decide +kernel
def v21 : State × Nat := (⟨45,9866975723526299648,1225031875286811851,6⟩,9866832649575727104)
theorem scan21 : (Fast.scan 12 v21.1 v21.2).all values.contains = true := by decide +kernel
def v22 : State × Nat := (⟨36,9866975723526299648,1224996759634199755,6⟩,9866975586087346176)
theorem scan22 : (Fast.scan 12 v22.1 v22.2).all values.contains = true := by decide +kernel
def v23 : State × Nat := (⟨51,16771609747516301312,75153818865648843,6⟩,16159120198193913856)
theorem scan23 : (Fast.scan 12 v23.1 v23.2).all values.contains = true := by decide +kernel
def v24 : State × Nat := (⟨53,16771609747516301312,81909218306704587,6⟩,14429737803842592768)
theorem scan24 : (Fast.scan 12 v24.1 v24.2).all values.contains = true := by decide +kernel
def v25 : State × Nat := (⟨51,16762602531081691136,75716768819070155,6⟩,16150112981759303680)
theorem scan25 : (Fast.scan 12 v25.1 v25.2).all values.contains = true := by decide +kernel
def v26 : State × Nat := (⟨54,16762602531081691136,91479367514866891,6⟩,12114887715635339264)
theorem scan26 : (Fast.scan 12 v26.1 v26.2).all values.contains = true := by decide +kernel
def v27 : State × Nat := (⟨34,16762602531081691136,73464986185254091,6⟩,16762602531081691136)
theorem scan27 : (Fast.scan 12 v27.1 v27.2).all values.contains = true := by decide +kernel
def v28 : State × Nat := (⟨53,16755847080099979264,85849867980653771,6⟩,14413975136426270720)
theorem scan28 : (Fast.scan 12 v28.1 v28.2).all values.contains = true := by decide +kernel
def v29 : State × Nat := (⟨54,16755847080099979264,94857067235394763,6⟩,12108132264653627392)
theorem scan29 : (Fast.scan 12 v29.1 v29.2).all values.contains = true := by decide +kernel
end C24Bank.F022
