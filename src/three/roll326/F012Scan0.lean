import F012Start
namespace C24Bank.F012
open C24 SnakePairProgram C3Affine
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v0 : State × Nat := (⟨51,5693868263000506368,51791395984265419,6⟩,5116281610790240256)
theorem scan0 : (Fast.scan 12 v0.1 v0.2).all values.contains = true := by decide +kernel
def v1 : State × Nat := (⟨63,5693868263000506368,9272911633025355979,6⟩,505580752633856000)
theorem scan1 : (Fast.scan 12 v1.1 v1.2).all values.contains = true := by decide +kernel
def v2 : State × Nat := (⟨51,14773125111779426304,16325548918722763,6⟩,14195538459569160192)
theorem scan2 : (Fast.scan 12 v2.1 v2.2).all values.contains = true := by decide +kernel
def v3 : State × Nat := (⟨57,14773125111779426304,158188937180893387,6⟩,14124604566381264896)
theorem scan3 : (Fast.scan 12 v3.1 v3.2).all values.contains = true := by decide +kernel
def v4 : State × Nat := (⟨63,5551969690366246912,11542725845220085963,6⟩,363682179999596544)
theorem scan4 : (Fast.scan 12 v4.1 v4.2).all values.contains = true := by decide +kernel
def v5 : State × Nat := (⟨57,5551969690366246912,2463468996441166027,6⟩,4903449144968085504)
theorem scan5 : (Fast.scan 12 v5.1 v5.2).all values.contains = true := by decide +kernel
def v6 : State × Nat := (⟨45,5551969690366246912,2319388992737398987,6⟩,5551826753854636032)
theorem scan6 : (Fast.scan 12 v6.1 v6.2).all values.contains = true := by decide +kernel
def v7 : State × Nat := (⟨45,14919456915296878592,13546120962658507,6⟩,14919313978785267712)
theorem scan7 : (Fast.scan 12 v7.1 v7.2).all values.contains = true := by decide +kernel
def v8 : State × Nat := (⟨51,3387462441272344576,60798595239006411,6⟩,2810438739015499776)
theorem scan8 : (Fast.scan 12 v8.1 v8.2).all values.contains = true := by decide +kernel
def v9 : State × Nat := (⟨63,3387462441272344576,9281918832280096971,6⟩,505017940119388160)
theorem scan9 : (Fast.scan 12 v9.1 v9.2).all values.contains = true := by decide +kernel
end C24Bank.F012
