import F169Start
namespace C24Bank.F169
open C24 SnakePairProgram C3Affine
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v10 : State × Nat := (⟨34,1220775048295743488,1008810732327837835,6⟩,1220774773417836544)
theorem scan10 : (Fast.scan 12 v10.1 v10.2).all values.contains = true := by decide +kernel
def v11 : State × Nat := (⟨10,1220775048295743488,1008810715147969675,6⟩,1220775048295743488)
theorem scan11 : (Fast.scan 12 v11.1 v11.2).all values.contains = true := by decide +kernel
def v12 : State × Nat := (⟨30,1220846532657414144,1008806318242308235,6⟩,1220846532653219840)
theorem scan12 : (Fast.scan 12 v12.1 v12.2).all values.contains = true := by decide +kernel
def v13 : State × Nat := (⟨18,1220846532657414144,1008806317168828555,6⟩,1220846532653219840)
theorem scan13 : (Fast.scan 12 v13.1 v13.2).all values.contains = true := by decide +kernel
def v14 : State × Nat := (⟨10,1220846532657414144,1008806317168567435,6⟩,1220846532657414144)
theorem scan14 : (Fast.scan 12 v14.1 v14.2).all values.contains = true := by decide +kernel
def v15 : State × Nat := (⟨60,14941761798669312,15708555500838756491,6⟩,10420569985254400)
theorem scan15 : (Fast.scan 12 v15.1 v15.2).all values.contains = true := by decide +kernel
def v16 : State × Nat := (⟨54,14941761798669312,14573648394741391499,6⟩,9311987382354944)
theorem scan16 : (Fast.scan 12 v16.1 v16.2).all values.contains = true := by decide +kernel
def v17 : State × Nat := (⟨46,14941761798669312,14555704364976087179,6⟩,14919496688206848)
theorem scan17 : (Fast.scan 12 v17.1 v17.2).all values.contains = true := by decide +kernel
def v18 : State × Nat := (⟨30,14941761798669312,14555633997305651339,6⟩,14941761727366144)
theorem scan18 : (Fast.scan 12 v18.1 v18.2).all values.contains = true := by decide +kernel
def v19 : State × Nat := (⟨54,1158926436968694784,9997991173332967563,6⟩,1153296662552380416)
theorem scan19 : (Fast.scan 12 v19.1 v19.2).all values.contains = true := by decide +kernel
end C24Bank.F169
