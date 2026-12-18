import F082Start
namespace C24Bank.F082
open C24 SnakePairProgram C3Affine
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v0 : State × Nat := (⟨51,5693727798242574336,51791395984298123,6⟩,5116141146032308224)
theorem scan0 : (Fast.scan 12 v0.1 v0.2).all values.contains = true := by decide +kernel
def v1 : State × Nat := (⟨63,5693727798242574336,9272911633025388683,6⟩,505581027511762944)
theorem scan1 : (Fast.scan 12 v1.1 v1.2).all values.contains = true := by decide +kernel
def v2 : State × Nat := (⟨51,14772984647021494272,16325548918755467,6⟩,14195397994811228160)
theorem scan2 : (Fast.scan 12 v2.1 v2.2).all values.contains = true := by decide +kernel
def v3 : State × Nat := (⟨57,14772984647021494272,158188937180926091,6⟩,14124464101623332864)
theorem scan3 : (Fast.scan 12 v3.1 v3.2).all values.contains = true := by decide +kernel
def v4 : State × Nat := (⟨63,5551829225608314880,11542725845220118667,6⟩,363682454877503488)
theorem scan4 : (Fast.scan 12 v4.1 v4.2).all values.contains = true := by decide +kernel
def v5 : State × Nat := (⟨57,5551829225608314880,2463468996441198731,6⟩,4903308680210153472)
theorem scan5 : (Fast.scan 12 v5.1 v5.2).all values.contains = true := by decide +kernel
def v6 : State × Nat := (⟨45,5551829225608314880,2319388992737431691,6⟩,5551827026585059328)
theorem scan6 : (Fast.scan 12 v6.1 v6.2).all values.contains = true := by decide +kernel
def v7 : State × Nat := (⟨45,14919316450538946560,13546120962691211,6⟩,14919314251515691008)
theorem scan7 : (Fast.scan 12 v7.1 v7.2).all values.contains = true := by decide +kernel
def v8 : State × Nat := (⟨51,3387321701636505600,60798595239039115,6⟩,2810297999379660800)
theorem scan8 : (Fast.scan 12 v8.1 v8.2).all values.contains = true := by decide +kernel
def v9 : State × Nat := (⟨63,3387321701636505600,9281918832280129675,6⟩,505017940119388160)
theorem scan9 : (Fast.scan 12 v9.1 v9.2).all values.contains = true := by decide +kernel
end C24Bank.F082
