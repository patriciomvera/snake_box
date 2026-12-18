import F089Start
namespace C24Bank.F089
open C24 SnakePairProgram C3Affine
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v10 : State × Nat := (⟨63,4673919974294683648,11673330234261816459,6⟩,26205158848331776)
theorem scan10 : (Fast.scan 12 v10.1 v10.2).all values.contains = true := by decide +kernel
def v11 : State × Nat := (⟨53,4673919974294683648,2458965396661781643,6⟩,4633387440207298560)
theorem scan11 : (Fast.scan 12 v11.1 v11.2).all values.contains = true := by decide +kernel
def v12 : State × Nat := (⟨45,4673919974294683648,2449993381779129483,6⟩,4673902244669685760)
theorem scan12 : (Fast.scan 12 v12.1 v12.2).all values.contains = true := by decide +kernel
def v13 : State × Nat := (⟨48,15047715425337999360,144959613123478667,6⟩,15042085925803786240)
theorem scan13 : (Fast.scan 12 v13.1 v13.2).all values.contains = true := by decide +kernel
def v14 : State × Nat := (⟨51,15047715425337999360,146929937960453259,6⟩,15010560728412192768)
theorem scan14 : (Fast.scan 12 v14.1 v14.2).all values.contains = true := by decide +kernel
def v15 : State × Nat := (⟨53,15047715425337999360,153685337401509003,6⟩,15007182891250614272)
theorem scan15 : (Fast.scan 12 v15.1 v15.2).all values.contains = true := by decide +kernel
def v16 : State × Nat := (⟨40,15059210819406397440,144118486728230027,6⟩,15059193227220353024)
theorem scan16 : (Fast.scan 12 v16.1 v16.2).all values.contains = true := by decide +kernel
def v17 : State × Nat := (⟨43,15059210819406397440,144126183309624459,6⟩,15059210819406397440)
theorem scan17 : (Fast.scan 12 v17.1 v17.2).all values.contains = true := by decide +kernel
def v18 : State × Nat := (⟨45,15059210819406397440,144152571588691083,6⟩,15059193089781399552)
theorem scan18 : (Fast.scan 12 v18.1 v18.2).all values.contains = true := by decide +kernel
end C24Bank.F089
