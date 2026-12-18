import F175Start
namespace C24Bank.F175
open C24 SnakePairProgram C3Affine
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v10 : State × Nat := (⟨46,2234100976305046528,63121038944280715,6⟩,2234078986072491008)
theorem scan10 : (Fast.scan 12 v10.1 v10.2).all values.contains = true := by decide +kernel
def v11 : State × Nat := (⟨18,2234171429874566144,63050395326652555,6⟩,2234171429807457280)
theorem scan11 : (Fast.scan 12 v11.1 v11.2).all values.contains = true := by decide +kernel
def v12 : State × Nat := (⟨30,2234171429874566144,63050396400132235,6⟩,2234171429807457280)
theorem scan12 : (Fast.scan 12 v12.1 v12.2).all values.contains = true := by decide +kernel
def v13 : State × Nat := (⟨48,5980885103646082048,48695171509952651,6⟩,5908827509608154112)
theorem scan13 : (Fast.scan 12 v13.1 v13.2).all values.contains = true := by decide +kernel
def v14 : State × Nat := (⟨58,5980885103646082048,336644072684953739,6⟩,1297137093067146240)
theorem scan14 : (Fast.scan 12 v14.1 v14.2).all values.contains = true := by decide +kernel
def v15 : State × Nat := (⟨34,5980885103646082048,48413713713111179,6⟩,5980880430721664000)
theorem scan15 : (Fast.scan 12 v15.1 v15.2).all values.contains = true := by decide +kernel
def v16 : State × Nat := (⟨18,5980885103646082048,48413696533504139,6⟩,5980885103574778880)
theorem scan16 : (Fast.scan 12 v16.1 v16.2).all values.contains = true := by decide +kernel
def v17 : State × Nat := (⟨58,5837042611499828224,911978925081534603,6⟩,1153294600920892416)
theorem scan17 : (Fast.scan 12 v17.1 v17.2).all values.contains = true := by decide +kernel
def v18 : State × Nat := (⟨57,5837042611499828224,767863737005678731,6⟩,5764982818438644736)
theorem scan18 : (Fast.scan 12 v18.1 v18.2).all values.contains = true := by decide +kernel
def v19 : State × Nat := (⟨43,5837042611499828224,623757345022845067,6⟩,5837036014430061568)
theorem scan19 : (Fast.scan 12 v19.1 v19.2).all values.contains = true := by decide +kernel
end C24Bank.F175
