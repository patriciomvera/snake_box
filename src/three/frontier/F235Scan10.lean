import F235Start
namespace C24Bank.F235
open C24 SnakePairProgram C3Affine
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v10 : State × Nat := (⟨46,795517708103058432,4634274388262289547,6⟩,795495717870502912)
theorem scan10 : (Fast.scan 12 v10.1 v10.2).all values.contains = true := by decide +kernel
def v11 : State × Nat := (⟨34,1083748067074900992,22518293148500107,6⟩,1083743669028389888)
theorem scan11 : (Fast.scan 12 v11.1 v11.2).all values.contains = true := by decide +kernel
def v12 : State × Nat := (⟨46,1083748067074900992,22588644712808587,6⟩,1083726076842345472)
theorem scan12 : (Fast.scan 12 v12.1 v12.2).all values.contains = true := by decide +kernel
def v13 : State × Nat := (⟨51,5512546011442316288,7599827325059211,6⟩,4900056462119928832)
theorem scan13 : (Fast.scan 12 v13.1 v13.2).all values.contains = true := by decide +kernel
def v14 : State × Nat := (⟨57,5512546011442316288,149463215587229835,6⟩,4936083060115637248)
theorem scan14 : (Fast.scan 12 v14.1 v14.2).all values.contains = true := by decide +kernel
def v15 : State × Nat := (⟨51,5368430806186329088,8162777278480523,6⟩,4755941256863941632)
theorem scan15 : (Fast.scan 12 v15.1 v15.2).all values.contains = true := by decide +kernel
def v16 : State × Nat := (⟨58,5368430806186329088,294141353616507019,6⟩,180279637341897728)
theorem scan16 : (Fast.scan 12 v16.1 v16.2).all values.contains = true := by decide +kernel
def v17 : State × Nat := (⟨34,5368430806186329088,5910994644664459,6⟩,5368426133261911040)
theorem scan17 : (Fast.scan 12 v17.1 v17.2).all values.contains = true := by decide +kernel
def v18 : State × Nat := (⟨18,5368430806186329088,5910977465057419,6⟩,5368430806119220224)
theorem scan18 : (Fast.scan 12 v18.1 v18.2).all values.contains = true := by decide +kernel
def v19 : State × Nat := (⟨57,5226566335592662016,220957859671736459,6⟩,4650103384265982976)
theorem scan19 : (Fast.scan 12 v19.1 v19.2).all values.contains = true := by decide +kernel
end C24Bank.F235
