import F166Start
namespace C24Bank.F166
open C24 SnakePairProgram C3Affine
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v20 : State × Nat := (⟨60,52666005680291840,6052837899957739659,6⟩,48144813866876928)
theorem scan20 : (Fast.scan 12 v20.1 v20.2).all values.contains = true := by decide +kernel
def v21 : State × Nat := (⟨54,52666005680291840,4917930793860374667,6⟩,12133334151856128)
theorem scan21 : (Fast.scan 12 v21.1 v21.2).all values.contains = true := by decide +kernel
def v22 : State × Nat := (⟨46,52666005680291840,4899986764095070347,6⟩,52648138616340480)
theorem scan22 : (Fast.scan 12 v22.1 v22.2).all values.contains = true := by decide +kernel
def v23 : State × Nat := (⟨51,10426496623915827200,291608076644032651,6⟩,10389904876943441920)
theorem scan23 : (Fast.scan 12 v23.1 v23.2).all values.contains = true := by decide +kernel
def v24 : State × Nat := (⟨48,10426496623915827200,289637751807058059,6⟩,10421430074335035392)
theorem scan24 : (Fast.scan 12 v24.1 v24.2).all values.contains = true := by decide +kernel
def v25 : State × Nat := (⟨54,10426496623915827200,307370675339829387,6⟩,10385963952387391488)
theorem scan25 : (Fast.scan 12 v25.1 v25.2).all values.contains = true := by decide +kernel
def v26 : State × Nat := (⟨34,10426496623915827200,289356294010216587,6⟩,10426496349037920256)
theorem scan26 : (Fast.scan 12 v26.1 v26.2).all values.contains = true := by decide +kernel
def v27 : State × Nat := (⟨43,10446964032866877440,288243571063038091,6⟩,10446961833843621888)
theorem scan27 : (Fast.scan 12 v27.1 v27.2).all values.contains = true := by decide +kernel
def v28 : State × Nat := (⟨40,10446964032866877440,288235874481643659,6⟩,10446944241657577472)
theorem scan28 : (Fast.scan 12 v28.1 v28.2).all values.contains = true := by decide +kernel
def v29 : State × Nat := (⟨46,10446964032866877440,288305143714193547,6⟩,10446946165802926080)
theorem scan29 : (Fast.scan 12 v29.1 v29.2).all values.contains = true := by decide +kernel
end C24Bank.F166
