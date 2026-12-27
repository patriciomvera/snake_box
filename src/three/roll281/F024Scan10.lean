import F024Start
namespace C24Bank.F024
open C24 SnakePairProgram C3Affine
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v10 : State × Nat := (⟨53,23383537431355392,12402913373845472459,6⟩,18316850409512960)
theorem scan10 : (Fast.scan 12 v10.1 v10.2).all values.contains = true := by decide +kernel
def v11 : State × Nat := (⟨45,23383537431355392,12393941358962820299,6⟩,23363608783093760)
theorem scan11 : (Fast.scan 12 v11.1 v11.2).all values.contains = true := by decide +kernel
def v12 : State × Nat := (⟨29,23383537431355392,12393906175127602379,6⟩,23383537127260160)
theorem scan12 : (Fast.scan 12 v12.1 v12.2).all values.contains = true := by decide +kernel
def v13 : State × Nat := (⟨54,1158325828437680128,10142106360905483467,6⟩,1153822228810309632)
theorem scan13 : (Fast.scan 12 v13.1 v13.2).all values.contains = true := by decide +kernel
def v14 : State × Nat := (⟨53,1158325828437680128,10133099161650742475,6⟩,1153259141415837696)
theorem scan14 : (Fast.scan 12 v14.1 v14.2).all values.contains = true := by decide +kernel
def v15 : State × Nat := (⟨45,1185312241829814272,10088239087237481675,6⟩,1185292313181552640)
theorem scan15 : (Fast.scan 12 v15.1 v15.2).all values.contains = true := by decide +kernel
def v16 : State × Nat := (⟨29,1185347425665032192,10088063168061392075,6⟩,1185347425360936960)
theorem scan16 : (Fast.scan 12 v16.1 v16.2).all values.contains = true := by decide +kernel
def v17 : State × Nat := (⟨48,3481479550866563072,867787353266078923,6⟩,3476975951239192576)
theorem scan17 : (Fast.scan 12 v17.1 v17.2).all values.contains = true := by decide +kernel
def v18 : State × Nat := (⟨53,3481479550866563072,876513077544109259,6⟩,1171132804584448000)
theorem scan18 : (Fast.scan 12 v18.1 v18.2).all values.contains = true := by decide +kernel
def v19 : State × Nat := (⟨54,3463746627333791744,920986123864392907,6⟩,3459243027706421248)
theorem scan19 : (Fast.scan 12 v19.1 v19.2).all values.contains = true := by decide +kernel
end C24Bank.F024
