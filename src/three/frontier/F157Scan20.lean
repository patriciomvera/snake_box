import F157Start
namespace C24Bank.F157
open C24 SnakePairProgram C3Affine
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v20 : State × Nat := (⟨34,9293761053416751104,360292386238144651,6⟩,9293760778538844160)
theorem scan20 : (Fast.scan 12 v20.1 v20.2).all values.contains = true := by decide +kernel
def v21 : State × Nat := (⟨10,9293761053416751104,360292369058276491,6⟩,9293761053416751104)
theorem scan21 : (Fast.scan 12 v21.1 v21.2).all values.contains = true := by decide +kernel
def v22 : State × Nat := (⟨51,14465665855561925632,75153819603869835,6⟩,13853176306239538176)
theorem scan22 : (Fast.scan 12 v22.1 v22.2).all values.contains = true := by decide +kernel
def v23 : State × Nat := (⟨53,14465665855561925632,81909219044925579,6⟩,14429636921104008192)
theorem scan23 : (Fast.scan 12 v23.1 v23.2).all values.contains = true := by decide +kernel
def v24 : State × Nat := (⟨51,14456658639127053312,75716769557291147,6⟩,13844169089804665856)
theorem scan24 : (Fast.scan 12 v24.1 v24.2).all values.contains = true := by decide +kernel
def v25 : State × Nat := (⟨54,14456658639127053312,91479368253087883,6⟩,9808943548798600192)
theorem scan25 : (Fast.scan 12 v25.1 v25.2).all values.contains = true := by decide +kernel
def v26 : State × Nat := (⟨34,14456658639127053312,73464986923475083,6⟩,14456653966202635264)
theorem scan26 : (Fast.scan 12 v26.1 v26.2).all values.contains = true := by decide +kernel
def v27 : State × Nat := (⟨18,14456658639127053312,73464969743868043,6⟩,14456658639122859008)
theorem scan27 : (Fast.scan 12 v27.1 v27.2).all values.contains = true := by decide +kernel
def v28 : State × Nat := (⟨53,14449903188146652160,85849868718874763,6⟩,14413874253688734720)
theorem scan28 : (Fast.scan 12 v28.1 v28.2).all values.contains = true := by decide +kernel
def v29 : State × Nat := (⟨54,14449903188146652160,94857067973615755,6⟩,9802188097818199040)
theorem scan29 : (Fast.scan 12 v29.1 v29.2).all values.contains = true := by decide +kernel
end C24Bank.F157
