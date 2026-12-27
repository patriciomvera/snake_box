import F243Start
namespace C24Bank.F243
open C24 SnakePairProgram C3Affine
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v20 : State × Nat := (⟨36,66441718212592640,1369111950344093835,6⟩,66441305895732224)
theorem scan20 : (Fast.scan 12 v20.1 v20.2).all values.contains = true := by decide +kernel
def v21 : State × Nat := (⟨12,66441718212592640,1369111881624621195,6⟩,66441718212592640)
theorem scan21 : (Fast.scan 12 v21.1 v21.2).all values.contains = true := by decide +kernel
def v22 : State × Nat := (⟨51,4656858835251631104,219831959528964235,6⟩,4620830038232667136)
theorem scan22 : (Fast.scan 12 v22.1 v22.2).all values.contains = true := by decide +kernel
def v23 : State × Nat := (⟨54,4656858835251631104,235594558224760971,6⟩,9143744923177984)
theorem scan23 : (Fast.scan 12 v23.1 v23.2).all values.contains = true := by decide +kernel
def v24 : State × Nat := (⟨34,4656858835251631104,217580176895148171,6⟩,4656854162327213056)
theorem scan24 : (Fast.scan 12 v24.1 v24.2).all values.contains = true := by decide +kernel
def v25 : State × Nat := (⟨18,4656858835251631104,217580159715541131,6⟩,4656858835180327936)
theorem scan25 : (Fast.scan 12 v25.1 v25.2).all values.contains = true := by decide +kernel
def v26 : State × Nat := (⟨53,4650103384270181376,229965058690547851,6⟩,4614074449812263936)
theorem scan26 : (Fast.scan 12 v26.1 v26.2).all values.contains = true := by decide +kernel
def v27 : State × Nat := (⟨54,4650103384270181376,238972257945288843,6⟩,2388293941728256)
theorem scan27 : (Fast.scan 12 v27.1 v27.2).all values.contains = true := by decide +kernel
def v28 : State × Nat := (⟨36,4650103384270181376,220957928155283595,6⟩,4650085379767276544)
theorem scan28 : (Fast.scan 12 v28.1 v28.2).all values.contains = true := by decide +kernel
def v29 : State × Nat := (⟨20,4650103384270181376,220957859436855435,6⟩,4650103384265987072)
theorem scan29 : (Fast.scan 12 v29.1 v29.2).all values.contains = true := by decide +kernel
end C24Bank.F243
