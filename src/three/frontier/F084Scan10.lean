import F084Start
namespace C24Bank.F084
open C24 SnakePairProgram C3Affine
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v10 : State × Nat := (⟨51,189761894513377280,6056215599174963339,6⟩,153170147540992000)
theorem scan10 : (Fast.scan 12 v10.1 v10.2).all values.contains = true := by decide +kernel
def v11 : State × Nat := (⟨48,189761894513377280,6054245274337988747,6⟩,189198944559955968)
theorem scan11 : (Fast.scan 12 v11.1 v11.2).all values.contains = true := by decide +kernel
def v12 : State × Nat := (⟨34,189761894513377280,6053963816541147275,6⟩,189761619635470336)
theorem scan12 : (Fast.scan 12 v12.1 v12.2).all values.contains = true := by decide +kernel
def v13 : State × Nat := (⟨18,189761894513377280,6053963799361540235,6⟩,189761894509182976)
theorem scan13 : (Fast.scan 12 v13.1 v13.2).all values.contains = true := by decide +kernel
def v14 : State × Nat := (⟨43,192285273699385344,6052851093593968779,6⟩,192283074676129792)
theorem scan14 : (Fast.scan 12 v14.1 v14.2).all values.contains = true := by decide +kernel
def v15 : State × Nat := (⟨40,192285273699385344,6052843397012574347,6⟩,192283074676129792)
theorem scan15 : (Fast.scan 12 v15.1 v15.2).all values.contains = true := by decide +kernel
def v16 : State × Nat := (⟨34,192285273699385344,6052842314680815755,6⟩,192284998821478400)
theorem scan16 : (Fast.scan 12 v16.1 v16.2).all values.contains = true := by decide +kernel
def v17 : State × Nat := (⟨27,192295186349424640,6052837899655762059,6⟩,192295186315870208)
theorem scan17 : (Fast.scan 12 v17.1 v17.2).all values.contains = true := by decide +kernel
def v18 : State × Nat := (⟨18,192295186349424640,6052837899521806475,6⟩,192295186345230336)
theorem scan18 : (Fast.scan 12 v18.1 v18.2).all values.contains = true := by decide +kernel
def v19 : State × Nat := (⟨53,721472265931456512,5827657918085910667,6⟩,720909178536984576)
theorem scan19 : (Fast.scan 12 v19.1 v19.2).all values.contains = true := by decide +kernel
end C24Bank.F084
