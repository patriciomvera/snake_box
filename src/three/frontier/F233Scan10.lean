import F233Start
namespace C24Bank.F233
open C24 SnakePairProgram C3Affine
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v10 : State × Nat := (⟨51,50237167313617920,363665672879767691,6⟩,13645420341232640)
theorem scan10 : (Fast.scan 12 v10.1 v10.2).all values.contains = true := by decide +kernel
def v11 : State × Nat := (⟨54,50237167313617920,379428271575564427,6⟩,9704495785182208)
theorem scan11 : (Fast.scan 12 v11.1 v11.2).all values.contains = true := by decide +kernel
def v12 : State × Nat := (⟨34,50237167313617920,361413890245951627,6⟩,50236892435710976)
theorem scan12 : (Fast.scan 12 v12.1 v12.2).all values.contains = true := by decide +kernel
def v13 : State × Nat := (⟨18,50237167313617920,361413873066344587,6⟩,50237167309423616)
theorem scan13 : (Fast.scan 12 v13.1 v13.2).all values.contains = true := by decide +kernel
def v14 : State × Nat := (⟨43,70424200799846400,360301167298773131,6⟩,70422001776590848)
theorem scan14 : (Fast.scan 12 v14.1 v14.2).all values.contains = true := by decide +kernel
def v15 : State × Nat := (⟨46,70424200799846400,360362739949928587,6⟩,70406333735895040)
theorem scan15 : (Fast.scan 12 v15.1 v15.2).all values.contains = true := by decide +kernel
def v16 : State × Nat := (⟨34,70424200799846400,360292388385620107,6⟩,70423925921939456)
theorem scan16 : (Fast.scan 12 v16.1 v16.2).all values.contains = true := by decide +kernel
def v17 : State × Nat := (⟨10,70424200799846400,360292371205751947,6⟩,70424200799846400)
theorem scan17 : (Fast.scan 12 v17.1 v17.2).all values.contains = true := by decide +kernel
def v18 : State × Nat := (⟨51,5242329002945020928,75153821751345291,6⟩,4629839453622633472)
theorem scan18 : (Fast.scan 12 v18.1 v18.2).all values.contains = true := by decide +kernel
def v19 : State × Nat := (⟨53,5242329002945020928,81909221192401035,6⟩,5206300068487103488)
theorem scan19 : (Fast.scan 12 v19.1 v19.2).all values.contains = true := by decide +kernel
end C24Bank.F233
