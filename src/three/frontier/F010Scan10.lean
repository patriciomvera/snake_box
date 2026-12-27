import F010Start
namespace C24Bank.F010
open C24 SnakePairProgram C3Affine
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v10 : State × Nat := (⟨45,13906135110570475520,216210165794361547,6⟩,13905994235643166720)
theorem scan10 : (Fast.scan 12 v10.1 v10.2).all values.contains = true := by decide +kernel
def v11 : State × Nat := (⟨63,2374138299949514752,10160120759633072331,6⟩,32125754081017856)
theorem scan11 : (Fast.scan 12 v11.1 v11.2).all values.contains = true := by decide +kernel
def v12 : State × Nat := (⟨51,2374138299949514752,939000522591981771,6⟩,2337546552977129472)
theorem scan12 : (Fast.scan 12 v12.1 v12.2).all values.contains = true := by decide +kernel
def v13 : State × Nat := (⟨43,2374138299949514752,936757518871318731,6⟩,2373995363437903872)
theorem scan13 : (Fast.scan 12 v13.1 v13.2).all values.contains = true := by decide +kernel
def v14 : State × Nat := (⟨27,2374138299949514752,936748722912514251,6⟩,2374138297802031104)
theorem scan14 : (Fast.scan 12 v14.1 v14.2).all values.contains = true := by decide +kernel
def v15 : State × Nat := (⟨63,2358384497480957952,14195346025757036747,6⟩,16371951612461056)
theorem scan15 : (Fast.scan 12 v15.1 v15.2).all values.contains = true := by decide +kernel
def v16 : State × Nat := (⟨54,2358384497480957952,4989988387411742923,6⟩,2317852100834623488)
theorem scan16 : (Fast.scan 12 v16.1 v16.2).all values.contains = true := by decide +kernel
def v17 : State × Nat := (⟨51,11579504717341917184,363665670195400907,6⟩,11542912970369531904)
theorem scan17 : (Fast.scan 12 v17.1 v17.2).all values.contains = true := by decide +kernel
def v18 : State × Nat := (⟨54,11579504717341917184,379428268891197643,6⟩,11538972320695582720)
theorem scan18 : (Fast.scan 12 v18.1 v18.2).all values.contains = true := by decide +kernel
def v19 : State × Nat := (⟨34,11579504717341917184,361413887561584843,6⟩,11579504717341917184)
theorem scan19 : (Fast.scan 12 v19.1 v19.2).all values.contains = true := by decide +kernel
end C24Bank.F010
