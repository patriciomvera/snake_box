import F043Start
namespace C24Bank.F043
open C24 SnakePairProgram C3Affine
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v20 : State × Nat := (⟨34,11599779709610893312,360292386774991051,6⟩,11599779709610893312)
theorem scan20 : (Fast.scan 12 v20.1 v20.2).all values.contains = true := by decide +kernel
def v21 : State × Nat := (⟨51,12159928124584501248,75153820140716235,6⟩,11547438575262113792)
theorem scan21 : (Fast.scan 12 v21.1 v21.2).all values.contains = true := by decide +kernel
def v22 : State × Nat := (⟨53,12159928124584501248,81909219581771979,6⟩,9818056180910792704)
theorem scan22 : (Fast.scan 12 v22.1 v22.2).all values.contains = true := by decide +kernel
def v23 : State × Nat := (⟨51,12150920908149628928,75716770094137547,6⟩,11538431358827241472)
theorem scan23 : (Fast.scan 12 v23.1 v23.2).all values.contains = true := by decide +kernel
def v24 : State × Nat := (⟨54,12150920908149628928,91479368789934283,6⟩,12114892111130664960)
theorem scan24 : (Fast.scan 12 v24.1 v24.2).all values.contains = true := by decide +kernel
def v25 : State × Nat := (⟨34,12150920908149628928,73464987460321483,6⟩,12150916510103117824)
theorem scan25 : (Fast.scan 12 v25.1 v25.2).all values.contains = true := by decide +kernel
def v26 : State × Nat := (⟨18,12150920908149628928,73464970280714443,6⟩,12150920908149628928)
theorem scan26 : (Fast.scan 12 v26.1 v26.2).all values.contains = true := by decide +kernel
def v27 : State × Nat := (⟨53,12144165457169227776,85849869255721163,6⟩,9802293513495519232)
theorem scan27 : (Fast.scan 12 v27.1 v27.2).all values.contains = true := by decide +kernel
def v28 : State × Nat := (⟨54,12144165457169227776,94857068510462155,6⟩,12108136660150263808)
theorem scan28 : (Fast.scan 12 v28.1 v28.2).all values.contains = true := by decide +kernel
def v29 : State × Nat := (⟨36,12144165457169227776,76842738720456907,6⟩,12144147727544229888)
theorem scan29 : (Fast.scan 12 v29.1 v29.2).all values.contains = true := by decide +kernel
end C24Bank.F043
