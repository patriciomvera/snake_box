import F074Start
namespace C24Bank.F074
open C24 SnakePairProgram C3Affine
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v10 : State × Nat := (⟨63,4680688567939497984,9943947978072969355,6⟩,32973752493146112)
theorem scan10 : (Fast.scan 12 v10.1 v10.2).all values.contains = true := by decide +kernel
def v11 : State × Nat := (⟨51,4680688567939497984,722827741031878795,6⟩,4643533871013691392)
theorem scan11 : (Fast.scan 12 v11.1 v11.2).all values.contains = true := by decide +kernel
def v12 : State × Nat := (⟨43,4680688567939497984,720584737311215755,6⟩,4680684169892986880)
theorem scan12 : (Fast.scan 12 v12.1 v12.2).all values.contains = true := by decide +kernel
def v13 : State × Nat := (⟨48,14183011102807556096,144959613844902027,6⟩,14177381603273342976)
theorem scan13 : (Fast.scan 12 v13.1 v13.2).all values.contains = true := by decide +kernel
def v14 : State × Nat := (⟨51,14183011102807556096,146929938681876619,6⟩,14145856405881749504)
theorem scan14 : (Fast.scan 12 v14.1 v14.2).all values.contains = true := by decide +kernel
def v15 : State × Nat := (⟨53,14183011102807556096,153685338122932363,6⟩,14142478568722268160)
theorem scan15 : (Fast.scan 12 v15.1 v15.2).all values.contains = true := by decide +kernel
def v16 : State × Nat := (⟨40,14194506496875954176,144118487449653387,6⟩,14194502098829443072)
theorem scan16 : (Fast.scan 12 v16.1 v16.2).all values.contains = true := by decide +kernel
def v17 : State × Nat := (⟨43,14194506496875954176,144126184031047819,6⟩,14194502098829443072)
theorem scan17 : (Fast.scan 12 v17.1 v17.2).all values.contains = true := by decide +kernel
def v18 : State × Nat := (⟨45,14194506496875954176,144152572310114443,6⟩,14194506359437000704)
theorem scan18 : (Fast.scan 12 v18.1 v18.2).all values.contains = true := by decide +kernel
end C24Bank.F074
