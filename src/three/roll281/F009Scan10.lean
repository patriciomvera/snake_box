import F009Start
namespace C24Bank.F009
open C24 SnakePairProgram C3Affine
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v10 : State × Nat := (⟨63,2374420874437591040,10088063165662253259,6⟩,32408328569094144)
theorem scan10 : (Fast.scan 12 v10.1 v10.2).all values.contains = true := by decide +kernel
def v11 : State × Nat := (⟨51,2374420874437591040,866942928621162699,6⟩,2337829127465205760)
theorem scan11 : (Fast.scan 12 v11.1 v11.2).all values.contains = true := by decide +kernel
def v12 : State × Nat := (⟨43,2374420874437591040,864699924900499659,6⟩,2374277937925980160)
theorem scan12 : (Fast.scan 12 v12.1 v12.2).all values.contains = true := by decide +kernel
def v13 : State × Nat := (⟨63,2502782259910672384,14123288431786217675,6⟩,160769714042175488)
theorem scan13 : (Fast.scan 12 v13.1 v13.2).all values.contains = true := by decide +kernel
def v14 : State × Nat := (⟨54,2502782259910672384,4917930793440923851,6⟩,2462249863264337920)
theorem scan14 : (Fast.scan 12 v14.1 v14.2).all values.contains = true := by decide +kernel
def v15 : State × Nat := (⟨51,11723621004795183104,291608076224581835,6⟩,11687029257822797824)
theorem scan15 : (Fast.scan 12 v15.1 v15.2).all values.contains = true := by decide +kernel
def v16 : State × Nat := (⟨48,11723621004795183104,289637751387607243,6⟩,11718554455214391296)
theorem scan16 : (Fast.scan 12 v16.1 v16.2).all values.contains = true := by decide +kernel
def v17 : State × Nat := (⟨54,11723621004795183104,307370674920378571,6⟩,11683088608148848640)
theorem scan17 : (Fast.scan 12 v17.1 v17.2).all values.contains = true := by decide +kernel
def v18 : State × Nat := (⟨34,11723621004795183104,289356293590765771,6⟩,11723621004795183104)
theorem scan18 : (Fast.scan 12 v18.1 v18.2).all values.contains = true := by decide +kernel
def v19 : State × Nat := (⟨43,11744158782490411008,288243570643587275,6⟩,11744015845978800128)
theorem scan19 : (Fast.scan 12 v19.1 v19.2).all values.contains = true := by decide +kernel
end C24Bank.F009
