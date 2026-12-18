import F102Start
namespace C24Bank.F102
open C24 SnakePairProgram C3Affine
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v20 : State × Nat := (⟨34,11599639247000436736,360292386775023755,6⟩,11599638972122529792)
theorem scan20 : (Fast.scan 12 v20.1 v20.2).all values.contains = true := by decide +kernel
def v21 : State × Nat := (⟨51,12159787661974044672,75153820140748939,6⟩,11547298112651657216)
theorem scan21 : (Fast.scan 12 v21.1 v21.2).all values.contains = true := by decide +kernel
def v22 : State × Nat := (⟨53,12159787661974044672,81909219581804683,6⟩,9817915718300336128)
theorem scan22 : (Fast.scan 12 v22.1 v22.2).all values.contains = true := by decide +kernel
def v23 : State × Nat := (⟨51,12150780445539172352,75716770094170251,6⟩,11538290896216784896)
theorem scan23 : (Fast.scan 12 v23.1 v23.2).all values.contains = true := by decide +kernel
def v24 : State × Nat := (⟨54,12150780445539172352,91479368789966987,6⟩,12114751373642301440)
theorem scan24 : (Fast.scan 12 v24.1 v24.2).all values.contains = true := by decide +kernel
def v25 : State × Nat := (⟨34,12150780445539172352,73464987460354187,6⟩,12150775772614754304)
theorem scan25 : (Fast.scan 12 v25.1 v25.2).all values.contains = true := by decide +kernel
def v26 : State × Nat := (⟨18,12150780445539172352,73464970280747147,6⟩,12150780445539172352)
theorem scan26 : (Fast.scan 12 v26.1 v26.2).all values.contains = true := by decide +kernel
def v27 : State × Nat := (⟨53,12144024994558771200,85849869255753867,6⟩,9802153050885062656)
theorem scan27 : (Fast.scan 12 v27.1 v27.2).all values.contains = true := by decide +kernel
def v28 : State × Nat := (⟨54,12144024994558771200,94857068510494859,6⟩,12107995922661900288)
theorem scan28 : (Fast.scan 12 v28.1 v28.2).all values.contains = true := by decide +kernel
def v29 : State × Nat := (⟨36,12144024994558771200,76842738720489611,6⟩,12144006990055866368)
theorem scan29 : (Fast.scan 12 v29.1 v29.2).all values.contains = true := by decide +kernel
end C24Bank.F102
