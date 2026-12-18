import F232Start
namespace C24Bank.F232
open C24 SnakePairProgram C3Affine
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v10 : State × Nat := (⟨51,68525361398284288,866942931305529483,6⟩,31933614425899008)
theorem scan10 : (Fast.scan 12 v10.1 v10.2).all values.contains = true := by decide +kernel
def v11 : State × Nat := (⟨43,68525361398284288,864699927584866443,6⟩,68523162375028736)
theorem scan11 : (Fast.scan 12 v11.1 v11.2).all values.contains = true := by decide +kernel
def v12 : State × Nat := (⟨54,196816378127187968,4917930796125290635,6⟩,156283706598752256)
theorem scan12 : (Fast.scan 12 v12.1 v12.2).all values.contains = true := by decide +kernel
def v13 : State × Nat := (⟨46,196816378127187968,4899986766359986315,6⟩,196798511063236608)
theorem scan13 : (Fast.scan 12 v13.1 v13.2).all values.contains = true := by decide +kernel
def v14 : State × Nat := (⟨51,194353454901100544,291608078908948619,6⟩,157761707928715264)
theorem scan14 : (Fast.scan 12 v14.1 v14.2).all values.contains = true := by decide +kernel
def v15 : State × Nat := (⟨48,194353454901100544,289637754071974027,6⟩,189286905320308736)
theorem scan15 : (Fast.scan 12 v15.1 v15.2).all values.contains = true := by decide +kernel
def v16 : State × Nat := (⟨54,194353454901100544,307370677604745355,6⟩,153820783372664832)
theorem scan16 : (Fast.scan 12 v16.1 v16.2).all values.contains = true := by decide +kernel
def v17 : State × Nat := (⟨34,194353454901100544,289356296275132555,6⟩,194353180023193600)
theorem scan17 : (Fast.scan 12 v17.1 v17.2).all values.contains = true := by decide +kernel
def v18 : State × Nat := (⟨43,214820863852150784,288243573327954059,6⟩,214818664828895232)
theorem scan18 : (Fast.scan 12 v18.1 v18.2).all values.contains = true := by decide +kernel
def v19 : State × Nat := (⟨40,214820863852150784,288235876746559627,6⟩,214801072642850816)
theorem scan19 : (Fast.scan 12 v19.1 v19.2).all values.contains = true := by decide +kernel
end C24Bank.F232
