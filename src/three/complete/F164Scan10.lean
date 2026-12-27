import F164Start
namespace C24Bank.F164
open C24 SnakePairProgram C3Affine
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v10 : State × Nat := (⟨54,15614647792688955392,19140299070939275,6⟩,10962429102737326080)
theorem scan10 : (Fast.scan 12 v10.1 v10.2).all values.contains = true := by decide +kernel
def v11 : State × Nat := (⟨34,15614647792688955392,1125917741326475,6⟩,15614643119764537344)
theorem scan11 : (Fast.scan 12 v11.1 v11.2).all values.contains = true := by decide +kernel
def v12 : State × Nat := (⟨43,15636236703504531456,13194793886859,6⟩,15059773752177852416)
theorem scan12 : (Fast.scan 12 v12.1 v12.2).all values.contains = true := by decide +kernel
def v13 : State × Nat := (⟨40,15636236703504531456,5498212492427,6⟩,15636216912295231488)
theorem scan13 : (Fast.scan 12 v13.1 v13.2).all values.contains = true := by decide +kernel
def v14 : State × Nat := (⟨46,15636236703504531456,74767445042315,6⟩,11024532818013192192)
theorem scan14 : (Fast.scan 12 v14.1 v14.2).all values.contains = true := by decide +kernel
def v15 : State × Nat := (⟨34,15636236703504531456,4415880733835,6⟩,15635110528719781888)
theorem scan15 : (Fast.scan 12 v15.1 v15.2).all values.contains = true := by decide +kernel
def v16 : State × Nat := (⟨63,1221411681634091008,10088063165964263563,6⟩,1185382884615127040)
theorem scan16 : (Fast.scan 12 v16.1 v16.2).all values.contains = true := by decide +kernel
def v17 : State × Nat := (⟨51,1221411681634091008,866942928923173003,6⟩,1184819934661705728)
theorem scan17 : (Fast.scan 12 v17.1 v17.2).all values.contains = true := by decide +kernel
def v18 : State × Nat := (⟨43,1221411681634091008,864699925202509963,6⟩,1221409482610835456)
theorem scan18 : (Fast.scan 12 v18.1 v18.2).all values.contains = true := by decide +kernel
def v19 : State × Nat := (⟨63,52666005680291840,14123288432088227979,6⟩,16637208661327872)
theorem scan19 : (Fast.scan 12 v19.1 v19.2).all values.contains = true := by decide +kernel
end C24Bank.F164
