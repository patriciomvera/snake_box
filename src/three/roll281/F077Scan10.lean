import F077Start
namespace C24Bank.F077
open C24 SnakePairProgram C3Affine
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v10 : State × Nat := (⟨45,4962137156306075648,2449993381980459147,6⟩,4962137018867122176)
theorem scan10 : (Fast.scan 12 v10.1 v10.2).all values.contains = true := by decide +kernel
def v11 : State × Nat := (⟨48,14183011102742544384,144959613324808331,6⟩,14177381603208331264)
theorem scan11 : (Fast.scan 12 v11.1 v11.2).all values.contains = true := by decide +kernel
def v12 : State × Nat := (⟨51,14183011102742544384,146929938161782923,6⟩,14145856405816737792)
theorem scan12 : (Fast.scan 12 v12.1 v12.2).all values.contains = true := by decide +kernel
def v13 : State × Nat := (⟨53,14183011102742544384,153685337602838667,6⟩,14142478568655159296)
theorem scan13 : (Fast.scan 12 v13.1 v13.2).all values.contains = true := by decide +kernel
def v14 : State × Nat := (⟨40,14194506496810942464,144118486929559691,6⟩,14194502098764431360)
theorem scan14 : (Fast.scan 12 v14.1 v14.2).all values.contains = true := by decide +kernel
def v15 : State × Nat := (⟨43,14194506496810942464,144126183510954123,6⟩,14194502098764431360)
theorem scan15 : (Fast.scan 12 v15.1 v15.2).all values.contains = true := by decide +kernel
def v16 : State × Nat := (⟨45,14194506496810942464,144152571790020747,6⟩,14194506359371988992)
theorem scan16 : (Fast.scan 12 v16.1 v16.2).all values.contains = true := by decide +kernel
end C24Bank.F077
