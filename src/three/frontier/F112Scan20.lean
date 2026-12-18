import F112Start
namespace C24Bank.F112
open C24 SnakePairProgram C3Affine
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v20 : State × Nat := (⟨36,9866839656814870528,1224996760707973259,6⟩,9866839244498010112)
theorem scan20 : (Fast.scan 12 v20.1 v20.2).all values.contains = true := by decide +kernel
def v21 : State × Nat := (⟨51,12159787662377484288,75153819939422347,6⟩,11547298113055096832)
theorem scan21 : (Fast.scan 12 v21.1 v21.2).all values.contains = true := by decide +kernel
def v22 : State × Nat := (⟨53,12159787662377484288,81909219380478091,6⟩,9817915718703775744)
theorem scan22 : (Fast.scan 12 v22.1 v22.2).all values.contains = true := by decide +kernel
def v23 : State × Nat := (⟨51,12150780445942874112,75716769892843659,6⟩,11538290896620486656)
theorem scan23 : (Fast.scan 12 v23.1 v23.2).all values.contains = true := by decide +kernel
def v24 : State × Nat := (⟨54,12150780445942874112,91479368588640395,6⟩,12114751374046003200)
theorem scan24 : (Fast.scan 12 v24.1 v24.2).all values.contains = true := by decide +kernel
def v25 : State × Nat := (⟨34,12150780445942874112,73464987259027595,6⟩,12150775773018456064)
theorem scan25 : (Fast.scan 12 v25.1 v25.2).all values.contains = true := by decide +kernel
def v26 : State × Nat := (⟨53,12144024994961162240,85849869054427275,6⟩,9802153051287453696)
theorem scan26 : (Fast.scan 12 v26.1 v26.2).all values.contains = true := by decide +kernel
def v27 : State × Nat := (⟨54,12144024994961162240,94857068309168267,6⟩,12107995923064291328)
theorem scan27 : (Fast.scan 12 v27.1 v27.2).all values.contains = true := by decide +kernel
def v28 : State × Nat := (⟨36,12144024994961162240,76842738519163019,6⟩,12144006990458257408)
theorem scan28 : (Fast.scan 12 v28.1 v28.2).all values.contains = true := by decide +kernel
def v29 : State × Nat := (⟨20,12144024994961162240,76842669800734859,6⟩,12144024994959065088)
theorem scan29 : (Fast.scan 12 v29.1 v29.2).all values.contains = true := by decide +kernel
end C24Bank.F112
