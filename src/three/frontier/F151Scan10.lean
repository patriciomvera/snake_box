import F151Start
namespace C24Bank.F151
open C24 SnakePairProgram C3Affine
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v10 : State × Nat := (⟨43,63686410760356864,2089679023461413003,6⟩,63684211737101312)
theorem scan10 : (Fast.scan 12 v10.1 v10.2).all values.contains = true := by decide +kernel
def v11 : State × Nat := (⟨27,63686410760356864,2089670227502608523,6⟩,63686410726802432)
theorem scan11 : (Fast.scan 12 v11.1 v11.2).all values.contains = true := by decide +kernel
def v12 : State × Nat := (⟨51,9269052828152759296,1516587174785495179,6⟩,9232461081180374016)
theorem scan12 : (Fast.scan 12 v12.1 v12.2).all values.contains = true := by decide +kernel
def v13 : State × Nat := (⟨54,9269052828152759296,1532349773481291915,6⟩,9233023756251694080)
theorem scan13 : (Fast.scan 12 v13.1 v13.2).all values.contains = true := by decide +kernel
def v14 : State × Nat := (⟨34,9269052828152759296,1514335392151679115,6⟩,9269052553274852352)
theorem scan14 : (Fast.scan 12 v14.1 v14.2).all values.contains = true := by decide +kernel
def v15 : State × Nat := (⟨18,9269052828152759296,1514335374972072075,6⟩,9269052828148564992)
theorem scan15 : (Fast.scan 12 v15.1 v15.2).all values.contains = true := by decide +kernel
def v16 : State × Nat := (⟨43,9289239861638987776,1513222669204500619,6⟩,9289237662615732224)
theorem scan16 : (Fast.scan 12 v16.1 v16.2).all values.contains = true := by decide +kernel
def v17 : State × Nat := (⟨46,9289239861638987776,1513284241855656075,6⟩,9289239586761080832)
theorem scan17 : (Fast.scan 12 v17.1 v17.2).all values.contains = true := by decide +kernel
def v18 : State × Nat := (⟨34,9289239861638987776,1513213890291347595,6⟩,9289239586761080832)
theorem scan18 : (Fast.scan 12 v18.1 v18.2).all values.contains = true := by decide +kernel
def v19 : State × Nat := (⟨10,9289239861638987776,1513213873111479435,6⟩,9289239861638987776)
theorem scan19 : (Fast.scan 12 v19.1 v19.2).all values.contains = true := by decide +kernel
end C24Bank.F151
