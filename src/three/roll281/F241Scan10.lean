import F241Start
namespace C24Bank.F241
open C24 SnakePairProgram C3Affine
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v10 : State × Nat := (⟨51,1221446866006183936,866942931070648459,6⟩,1184855119033798656)
theorem scan10 : (Fast.scan 12 v10.1 v10.2).all values.contains = true := by decide +kernel
def v11 : State × Nat := (⟨43,1221446866006183936,864699927349985419,6⟩,1221444666982928384)
theorem scan11 : (Fast.scan 12 v11.1 v11.2).all values.contains = true := by decide +kernel
def v12 : State × Nat := (⟨60,52701190052384768,6052837901987774603,6⟩,48179998238969856)
theorem scan12 : (Fast.scan 12 v12.1 v12.2).all values.contains = true := by decide +kernel
def v13 : State × Nat := (⟨54,52701190052384768,4917930795890409611,6⟩,12168518523949056)
theorem scan13 : (Fast.scan 12 v13.1 v13.2).all values.contains = true := by decide +kernel
def v14 : State × Nat := (⟨46,52701190052384768,4899986766125105291,6⟩,52683322988433408)
theorem scan14 : (Fast.scan 12 v14.1 v14.2).all values.contains = true := by decide +kernel
def v15 : State × Nat := (⟨51,1203159771433144320,291608078674067595,6⟩,1166568024460759040)
theorem scan15 : (Fast.scan 12 v15.1 v15.2).all values.contains = true := by decide +kernel
def v16 : State × Nat := (⟨48,1203159771433144320,289637753837093003,6⟩,1198093221852352512)
theorem scan16 : (Fast.scan 12 v16.1 v16.2).all values.contains = true := by decide +kernel
def v17 : State × Nat := (⟨54,1203159771433144320,307370677369864331,6⟩,1162627099904708608)
theorem scan17 : (Fast.scan 12 v17.1 v17.2).all values.contains = true := by decide +kernel
def v18 : State × Nat := (⟨34,1203159771433144320,289356296040251531,6⟩,1203159496555237376)
theorem scan18 : (Fast.scan 12 v18.1 v18.2).all values.contains = true := by decide +kernel
def v19 : State × Nat := (⟨43,1223627180384194560,288243573093073035,6⟩,1223624981360939008)
theorem scan19 : (Fast.scan 12 v19.1 v19.2).all values.contains = true := by decide +kernel
end C24Bank.F241
