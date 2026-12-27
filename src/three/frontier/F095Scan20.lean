import F095Start
namespace C24Bank.F095
open C24 SnakePairProgram C3Affine
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v20 : State × Nat := (⟨20,9289283859149488128,1513209475133129867,6⟩,9289283859143196672)
theorem scan20 : (Fast.scan 12 v20.1 v20.2).all values.contains = true := by decide +kernel
def v21 : State × Nat := (⟨51,11583322512333733888,363384195000616075,6⟩,11547293715314769920)
theorem scan21 : (Fast.scan 12 v21.1 v21.2).all values.contains = true := by decide +kernel
def v22 : State × Nat := (⟨53,11583322512333733888,370139594441671819,6⟩,9241450568660025344)
theorem scan22 : (Fast.scan 12 v22.1 v22.2).all values.contains = true := by decide +kernel
def v23 : State × Nat := (⟨53,11567559844917411840,374080244115621003,6⟩,9225687901243703296)
theorem scan23 : (Fast.scan 12 v23.1 v23.2).all values.contains = true := by decide +kernel
def v24 : State × Nat := (⟨54,11567559844917411840,383087443370361995,6⟩,11531530773016346624)
theorem scan24 : (Fast.scan 12 v24.1 v24.2).all values.contains = true := by decide +kernel
def v25 : State × Nat := (⟨36,11567559844917411840,365073113580356747,6⟩,11567541840414507008)
theorem scan25 : (Fast.scan 12 v25.1 v25.2).all values.contains = true := by decide +kernel
def v26 : State × Nat := (⟨20,11567559844917411840,365073044861928587,6⟩,11567559844642684928)
theorem scan26 : (Fast.scan 12 v26.1 v26.2).all values.contains = true := by decide +kernel
def v27 : State × Nat := (⟨43,11599584289308540928,360300064884704395,6⟩,11599584289308540928)
theorem scan27 : (Fast.scan 12 v27.1 v27.2).all values.contains = true := by decide +kernel
def v28 : State × Nat := (⟨45,11599584289308540928,360326453163771019,6⟩,9293741142655893504)
theorem scan28 : (Fast.scan 12 v28.1 v28.2).all values.contains = true := by decide +kernel
def v29 : State × Nat := (⟨45,11599593016682086400,360341846326559883,6⟩,9293749870029438976)
theorem scan29 : (Fast.scan 12 v29.1 v29.2).all values.contains = true := by decide +kernel
end C24Bank.F095
