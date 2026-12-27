import F050Start
namespace C24Bank.F050
open C24 SnakePairProgram C3Affine
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v10 : State × Nat := (⟨60,62378816520069120,3602879703205036235,6⟩,57857624706654208)
theorem scan10 : (Fast.scan 12 v10.1 v10.2).all values.contains = true := by decide +kernel
def v11 : State × Nat := (⟨63,62378816520069120,11673330235452965067,6⟩,26209282012749824)
theorem scan11 : (Fast.scan 12 v11.1 v11.2).all values.contains = true := by decide +kernel
def v12 : State × Nat := (⟨53,62378816520069120,2458965397852930251,6⟩,21846282432684032)
theorem scan12 : (Fast.scan 12 v12.1 v12.2).all values.contains = true := by decide +kernel
def v13 : State × Nat := (⟨45,62378816520069120,2449993382970278091,6⟩,62220349406707712)
theorem scan13 : (Fast.scan 12 v13.1 v13.2).all values.contains = true := by decide +kernel
def v14 : State × Nat := (⟨48,10436174267563384832,144959614314627275,6⟩,10430544768029171712)
theorem scan14 : (Fast.scan 12 v14.1 v14.2).all values.contains = true := by decide +kernel
def v15 : State × Nat := (⟨51,10436174267563384832,146929939151601867,6⟩,10399019570637578240)
theorem scan15 : (Fast.scan 12 v15.1 v15.2).all values.contains = true := by decide +kernel
def v16 : State × Nat := (⟨53,10436174267563384832,153685338592657611,6⟩,10395641733475999744)
theorem scan16 : (Fast.scan 12 v16.1 v16.2).all values.contains = true := by decide +kernel
def v17 : State × Nat := (⟨40,10447669661631782912,144118487919378635,6⟩,10447647671399227392)
theorem scan17 : (Fast.scan 12 v17.1 v17.2).all values.contains = true := by decide +kernel
def v18 : State × Nat := (⟨43,10447669661631782912,144126184500773067,6⟩,10447524526096916480)
theorem scan18 : (Fast.scan 12 v18.1 v18.2).all values.contains = true := by decide +kernel
def v19 : State × Nat := (⟨45,10447669661631782912,144152572779839691,6⟩,10447511194518421504)
theorem scan19 : (Fast.scan 12 v19.1 v19.2).all values.contains = true := by decide +kernel
end C24Bank.F050
