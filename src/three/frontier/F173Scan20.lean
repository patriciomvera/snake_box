import F173Start
namespace C24Bank.F173
open C24 SnakePairProgram C3Affine
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v20 : State × Nat := (⟨40,14449903189283308544,76843768693694603,6⟩,14449879000027497472)
theorem scan20 : (Fast.scan 12 v20.1 v20.2).all values.contains = true := by decide +kernel
def v21 : State × Nat := (⟨24,14449903189283308544,76842669198844043,6⟩,14449903189216199680)
theorem scan21 : (Fast.scan 12 v21.1 v21.2).all values.contains = true := by decide +kernel
def v22 : State × Nat := (⟨63,760562309461705728,14992483160056438923,6⟩,148072760139318272)
theorem scan22 : (Fast.scan 12 v22.1 v22.2).all values.contains = true := by decide +kernel
def v23 : State × Nat := (⟨58,760562309461705728,6057341499353374859,6⟩,182971259137819648)
theorem scan23 : (Fast.scan 12 v23.1 v23.2).all values.contains = true := by decide +kernel
def v24 : State × Nat := (⟨46,760562309461705728,5769181491945840779,6⟩,760557636537287680)
theorem scan24 : (Fast.scan 12 v24.1 v24.2).all values.contains = true := by decide +kernel
def v25 : State × Nat := (⟨30,760562309461705728,5769111124275404939,6⟩,760562309394596864)
theorem scan25 : (Fast.scan 12 v25.1 v25.2).all values.contains = true := by decide +kernel
def v26 : State × Nat := (⟨57,9839888428530140160,1373597886888059019,6⟩,9262862527250039808)
theorem scan26 : (Fast.scan 12 v26.1 v26.2).all values.contains = true := by decide +kernel
def v27 : State × Nat := (⟨58,9839888428530140160,1517713074963914891,6⟩,9262297378206254080)
theorem scan27 : (Fast.scan 12 v27.1 v27.2).all values.contains = true := by decide +kernel
def v28 : State × Nat := (⟨40,9839888428530140160,1229483798323830923,6⟩,9839881831460373504)
theorem scan28 : (Fast.scan 12 v28.1 v28.2).all values.contains = true := by decide +kernel
def v29 : State × Nat := (⟨24,9839888428530140160,1229482698828980363,6⟩,9839888428463031296)
theorem scan29 : (Fast.scan 12 v29.1 v29.2).all values.contains = true := by decide +kernel
end C24Bank.F173
