import F143Start
namespace C24Bank.F143
open C24 SnakePairProgram C3Affine
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v10 : State × Nat := (⟨48,14183046287114634240,144959613324800139,6⟩,14177416787580421120)
theorem scan10 : (Fast.scan 12 v10.1 v10.2).all values.contains = true := by decide +kernel
def v11 : State × Nat := (⟨51,14183046287114634240,146929938161774731,6⟩,14145891590188827648)
theorem scan11 : (Fast.scan 12 v11.1 v11.2).all values.contains = true := by decide +kernel
def v12 : State × Nat := (⟨53,14183046287114634240,153685337602830475,6⟩,14142513753027249152)
theorem scan12 : (Fast.scan 12 v12.1 v12.2).all values.contains = true := by decide +kernel
def v13 : State × Nat := (⟨40,14194576865555121152,144118486929551499,6⟩,14194572467508610048)
theorem scan13 : (Fast.scan 12 v13.1 v13.2).all values.contains = true := by decide +kernel
def v14 : State × Nat := (⟨43,14194576865555121152,144126183510945931,6⟩,14194572467508610048)
theorem scan14 : (Fast.scan 12 v14.1 v14.2).all values.contains = true := by decide +kernel
end C24Bank.F143
