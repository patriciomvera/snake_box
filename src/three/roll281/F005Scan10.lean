import F005Start
namespace C24Bank.F005
open C24 SnakePairProgram C3Affine
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v10 : State × Nat := (⟨63,4680829030545752064,9943947978072936651,6⟩,32973477611044864)
theorem scan10 : (Fast.scan 12 v10.1 v10.2).all values.contains = true := by decide +kernel
def v11 : State × Nat := (⟨51,4680829030545752064,722827741031846091,6⟩,4643674333619945472)
theorem scan11 : (Fast.scan 12 v11.1 v11.2).all values.contains = true := by decide +kernel
def v12 : State × Nat := (⟨43,4680829030545752064,720584737311183051,6⟩,4680683895010885632)
theorem scan12 : (Fast.scan 12 v12.1 v12.2).all values.contains = true := by decide +kernel
def v13 : State × Nat := (⟨48,14183151565413810176,144959613844869323,6⟩,14177522065879597056)
theorem scan13 : (Fast.scan 12 v13.1 v13.2).all values.contains = true := by decide +kernel
def v14 : State × Nat := (⟨51,14183151565413810176,146929938681843915,6⟩,14145996868488003584)
theorem scan14 : (Fast.scan 12 v14.1 v14.2).all values.contains = true := by decide +kernel
def v15 : State × Nat := (⟨53,14183151565413810176,153685338122899659,6⟩,14142619031328522240)
theorem scan15 : (Fast.scan 12 v15.1 v15.2).all values.contains = true := by decide +kernel
def v16 : State × Nat := (⟨40,14194646959482208256,144118487449620683,6⟩,14194642561435697152)
theorem scan16 : (Fast.scan 12 v16.1 v16.2).all values.contains = true := by decide +kernel
def v17 : State × Nat := (⟨43,14194646959482208256,144126184031015115,6⟩,14194501823947341824)
theorem scan17 : (Fast.scan 12 v17.1 v17.2).all values.contains = true := by decide +kernel
def v18 : State × Nat := (⟨45,14194646959482208256,144152572310081739,6⟩,14194506084554899456)
theorem scan18 : (Fast.scan 12 v18.1 v18.2).all values.contains = true := by decide +kernel
end C24Bank.F005
