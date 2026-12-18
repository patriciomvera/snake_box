import F008Start
namespace C24Bank.F008
open C24 SnakePairProgram C3Affine
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v10 : State × Nat := (⟨53,4962277621059813376,2458965396863078603,6⟩,4921745086972428288)
theorem scan10 : (Fast.scan 12 v10.1 v10.2).all values.contains = true := by decide +kernel
def v11 : State × Nat := (⟨45,4962277621059813376,2449993381980426443,6⟩,4962136746132504576)
theorem scan11 : (Fast.scan 12 v11.1 v11.2).all values.contains = true := by decide +kernel
def v12 : State × Nat := (⟨48,14183151567496282112,144959613324775627,6⟩,14177522067962068992)
theorem scan12 : (Fast.scan 12 v12.1 v12.2).all values.contains = true := by decide +kernel
def v13 : State × Nat := (⟨51,14183151567496282112,146929938161750219,6⟩,14145996870570475520)
theorem scan13 : (Fast.scan 12 v13.1 v13.2).all values.contains = true := by decide +kernel
def v14 : State × Nat := (⟨53,14183151567496282112,153685337602805963,6⟩,14142619033408897024)
theorem scan14 : (Fast.scan 12 v14.1 v14.2).all values.contains = true := by decide +kernel
def v15 : State × Nat := (⟨40,14194646961564680192,144118486929526987,6⟩,14194642563518169088)
theorem scan15 : (Fast.scan 12 v15.1 v15.2).all values.contains = true := by decide +kernel
def v16 : State × Nat := (⟨43,14194646961564680192,144126183510921419,6⟩,14194501826029813760)
theorem scan16 : (Fast.scan 12 v16.1 v16.2).all values.contains = true := by decide +kernel
def v17 : State × Nat := (⟨45,14194646961564680192,144152571789988043,6⟩,14194506086637371392)
theorem scan17 : (Fast.scan 12 v17.1 v17.2).all values.contains = true := by decide +kernel
end C24Bank.F008
