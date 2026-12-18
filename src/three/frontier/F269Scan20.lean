import F269Start
namespace C24Bank.F269
open C24 SnakePairProgram C3Affine
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v20 : State × Nat := (⟨51,6962704043423567872,75716771100786827,6⟩,6926675246404603904)
theorem scan20 : (Fast.scan 12 v20.1 v20.2).all values.contains = true := by decide +kernel
def v21 : State × Nat := (⟨54,6962704043423567872,91479369796583563,6⟩,2314988953095114752)
theorem scan21 : (Fast.scan 12 v21.1 v21.2).all values.contains = true := by decide +kernel
def v22 : State × Nat := (⟨34,6962704043423567872,73464988466970763,6⟩,6962699370499149824)
theorem scan22 : (Fast.scan 12 v22.1 v22.2).all values.contains = true := by decide +kernel
def v23 : State × Nat := (⟨53,6955948592441856000,85849870262370443,6⟩,4614076648768147456)
theorem scan23 : (Fast.scan 12 v23.1 v23.2).all values.contains = true := by decide +kernel
def v24 : State × Nat := (⟨54,6955948592441856000,94857069517111435,6⟩,2308233502113402880)
theorem scan24 : (Fast.scan 12 v24.1 v24.2).all values.contains = true := by decide +kernel
def v25 : State × Nat := (⟨36,6955948592441856000,76842739727106187,6⟩,6955930587938951168)
theorem scan25 : (Fast.scan 12 v25.1 v25.2).all values.contains = true := by decide +kernel
def v26 : State × Nat := (⟨20,6955948592441856000,76842671008678027,6⟩,6955948592435564544)
theorem scan26 : (Fast.scan 12 v26.1 v26.2).all values.contains = true := by decide +kernel
def v27 : State × Nat := (⟨43,6989094538693316608,72069691031453835,6⟩,6989094538693316608)
theorem scan27 : (Fast.scan 12 v27.1 v27.2).all values.contains = true := by decide +kernel
def v28 : State × Nat := (⟨45,6989094538693316608,72096079310520459,6⟩,4683251392040669184)
theorem scan28 : (Fast.scan 12 v28.1 v28.2).all values.contains = true := by decide +kernel
def v29 : State × Nat := (⟨43,6989059337141358592,72071890054709387,6⟩,6989059337141358592)
theorem scan29 : (Fast.scan 12 v29.1 v29.2).all values.contains = true := by decide +kernel
end C24Bank.F269
