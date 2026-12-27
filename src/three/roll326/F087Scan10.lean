import F087Start
namespace C24Bank.F087
open C24 SnakePairProgram C3Affine
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v10 : State × Nat := (⟨40,13906051820556386304,216173881860342923,6⟩,13906034228370341888)
theorem scan10 : (Fast.scan 12 v10.1 v10.2).all values.contains = true := by decide +kernel
def v11 : State × Nat := (⟨60,4673919974563119104,3602879702131328139,6⟩,57712764053880832)
theorem scan11 : (Fast.scan 12 v11.1 v11.2).all values.contains = true := by decide +kernel
def v12 : State × Nat := (⟨63,4673919974563119104,11673330234379256971,6⟩,26205159116767232)
theorem scan12 : (Fast.scan 12 v12.1 v12.2).all values.contains = true := by decide +kernel
def v13 : State × Nat := (⟨53,4673919974563119104,2458965396779222155,6⟩,4633387440475734016)
theorem scan13 : (Fast.scan 12 v13.1 v13.2).all values.contains = true := by decide +kernel
def v14 : State × Nat := (⟨45,4673919974563119104,2449993381896569995,6⟩,4673902244938121216)
theorem scan14 : (Fast.scan 12 v14.1 v14.2).all values.contains = true := by decide +kernel
def v15 : State × Nat := (⟨48,15047715425606434816,144959613240919179,6⟩,15042085926072221696)
theorem scan15 : (Fast.scan 12 v15.1 v15.2).all values.contains = true := by decide +kernel
def v16 : State × Nat := (⟨51,15047715425606434816,146929938077893771,6⟩,15010560728680628224)
theorem scan16 : (Fast.scan 12 v16.1 v16.2).all values.contains = true := by decide +kernel
def v17 : State × Nat := (⟨53,15047715425606434816,153685337518949515,6⟩,15007182891519049728)
theorem scan17 : (Fast.scan 12 v17.1 v17.2).all values.contains = true := by decide +kernel
def v18 : State × Nat := (⟨40,15059210819674832896,144118486845670539,6⟩,15059193227488788480)
theorem scan18 : (Fast.scan 12 v18.1 v18.2).all values.contains = true := by decide +kernel
def v19 : State × Nat := (⟨43,15059210819674832896,144126183427064971,6⟩,15059210819674832896)
theorem scan19 : (Fast.scan 12 v19.1 v19.2).all values.contains = true := by decide +kernel
end C24Bank.F087
