import F141Start
namespace C24Bank.F141
open C24 SnakePairProgram C3Affine
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v10 : State × Nat := (⟨51,12331505797440734208,21392099576426635,6⟩,11754482095183889408)
theorem scan10 : (Fast.scan 12 v10.1 v10.2).all values.contains = true := by decide +kernel
def v11 : State × Nat := (⟨48,12331505797440734208,19421774739452043,6⟩,12258885253449384960)
theorem scan11 : (Fast.scan 12 v11.1 v11.2).all values.contains = true := by decide +kernel
def v12 : State × Nat := (⟨58,12331505797440734208,307370675914453131,6⟩,11682983053052871680)
theorem scan12 : (Fast.scan 12 v12.1 v12.2).all values.contains = true := by decide +kernel
def v13 : State × Nat := (⟨34,12331505797440734208,19140316942610571,6⟩,12331501399394223104)
theorem scan13 : (Fast.scan 12 v13.1 v13.2).all values.contains = true := by decide +kernel
def v14 : State × Nat := (⟨36,12622199010919187456,18014743453282443,6⟩,12622198873480233984)
theorem scan14 : (Fast.scan 12 v14.1 v14.2).all values.contains = true := by decide +kernel
def v15 : State × Nat := (⟨34,12622199010919187456,18014691913674891,6⟩,12622194612872676352)
theorem scan15 : (Fast.scan 12 v15.1 v15.2).all values.contains = true := by decide +kernel
def v16 : State × Nat := (⟨46,12622199010919187456,18085043477983371,6⟩,12622194612872676352)
theorem scan16 : (Fast.scan 12 v16.1 v16.2).all values.contains = true := by decide +kernel
end C24Bank.F141
