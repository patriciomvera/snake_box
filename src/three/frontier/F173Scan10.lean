import F173Start
namespace C24Bank.F173
open C24 SnakePairProgram C3Affine
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v10 : State × Nat := (⟨34,10307084920782324736,22518290734686347,6⟩,10307080522735813632)
theorem scan10 : (Fast.scan 12 v10.1 v10.2).all values.contains = true := by decide +kernel
def v11 : State × Nat := (⟨46,10307084920782324736,22588642298994827,6⟩,10307062930549769216)
theorem scan11 : (Fast.scan 12 v11.1 v11.2).all values.contains = true := by decide +kernel
def v12 : State × Nat := (⟨51,14735882865149740032,7599824911245451,6⟩,14123393315827352576)
theorem scan12 : (Fast.scan 12 v12.1 v12.2).all values.contains = true := by decide +kernel
def v13 : State × Nat := (⟨57,14735882865149740032,149463213173416075,6⟩,14159419913823060992)
theorem scan13 : (Fast.scan 12 v13.1 v13.2).all values.contains = true := by decide +kernel
def v14 : State × Nat := (⟨51,14591767659893752832,8162774864666763,6⟩,13979278110571365376)
theorem scan14 : (Fast.scan 12 v14.1 v14.2).all values.contains = true := by decide +kernel
def v15 : State × Nat := (⟨58,14591767659893752832,294141351202693259,6⟩,9403616491049321472)
theorem scan15 : (Fast.scan 12 v15.1 v15.2).all values.contains = true := by decide +kernel
def v16 : State × Nat := (⟨34,14591767659893752832,5910992230850699,6⟩,14591762986969334784)
theorem scan16 : (Fast.scan 12 v16.1 v16.2).all values.contains = true := by decide +kernel
def v17 : State × Nat := (⟨18,14591767659893752832,5910975051243659,6⟩,14591767659826643968)
theorem scan17 : (Fast.scan 12 v17.1 v17.2).all values.contains = true := by decide +kernel
def v18 : State × Nat := (⟨57,14449903189283308544,220957857257922699,6⟩,13873440237956629504)
theorem scan18 : (Fast.scan 12 v18.1 v18.2).all values.contains = true := by decide +kernel
def v19 : State × Nat := (⟨58,14449903189283308544,365073045333778571,6⟩,9261752020438877184)
theorem scan19 : (Fast.scan 12 v19.1 v19.2).all values.contains = true := by decide +kernel
end C24Bank.F173
