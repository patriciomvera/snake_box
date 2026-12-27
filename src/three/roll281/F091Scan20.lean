import F091Start
namespace C24Bank.F091
open C24 SnakePairProgram C3Affine
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v20 : State × Nat := (⟨20,9839848845379371008,1229482698357130379,6⟩,9839848845373079552)
theorem scan20 : (Fast.scan 12 v20.1 v20.2).all values.contains = true := by decide +kernel
def v21 : State × Nat := (⟨45,9866835258772553728,1225031875286844555,6⟩,9866832922310344704)
theorem scan21 : (Fast.scan 12 v21.1 v21.2).all values.contains = true := by decide +kernel
def v22 : State × Nat := (⟨36,9866835258772553728,1224996759634232459,6⟩,9866834846455693312)
theorem scan22 : (Fast.scan 12 v22.1 v22.2).all values.contains = true := by decide +kernel
def v23 : State × Nat := (⟨51,16771469282762555392,75153818865681547,6⟩,16158979733440167936)
theorem scan23 : (Fast.scan 12 v23.1 v23.2).all values.contains = true := by decide +kernel
def v24 : State × Nat := (⟨53,16771469282762555392,81909218306737291,6⟩,14429597339088846848)
theorem scan24 : (Fast.scan 12 v24.1 v24.2).all values.contains = true := by decide +kernel
def v25 : State × Nat := (⟨51,16762462066327945216,75716768819102859,6⟩,16149972517005557760)
theorem scan25 : (Fast.scan 12 v25.1 v25.2).all values.contains = true := by decide +kernel
def v26 : State × Nat := (⟨54,16762462066327945216,91479367514899595,6⟩,12114746975999492096)
theorem scan26 : (Fast.scan 12 v26.1 v26.2).all values.contains = true := by decide +kernel
def v27 : State × Nat := (⟨34,16762462066327945216,73464986185286795,6⟩,16762461791450038272)
theorem scan27 : (Fast.scan 12 v27.1 v27.2).all values.contains = true := by decide +kernel
def v28 : State × Nat := (⟨53,16755706615346233344,85849867980686475,6⟩,14413834671672524800)
theorem scan28 : (Fast.scan 12 v28.1 v28.2).all values.contains = true := by decide +kernel
def v29 : State × Nat := (⟨54,16755706615346233344,94857067235427467,6⟩,12107991525017780224)
theorem scan29 : (Fast.scan 12 v29.1 v29.2).all values.contains = true := by decide +kernel
end C24Bank.F091
