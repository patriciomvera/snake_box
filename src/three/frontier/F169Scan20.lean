import F169Start
namespace C24Bank.F169
open C24 SnakePairProgram C3Affine
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v20 : State × Nat := (⟨53,1158926436968694784,9988983974078226571,6⟩,1154422699902370816)
theorem scan20 : (Fast.scan 12 v20.1 v20.2).all values.contains = true := by decide +kernel
def v21 : State × Nat := (⟨48,5778212262587139072,724235115646984331,6⟩,5773708662959768576)
theorem scan21 : (Fast.scan 12 v21.1 v21.2).all values.contains = true := by decide +kernel
def v22 : State × Nat := (⟨54,5778212262587139072,741968039179755659,6⟩,1162022369650279424)
theorem scan22 : (Fast.scan 12 v22.1 v22.2).all values.contains = true := by decide +kernel
def v23 : State × Nat := (⟨34,5778212262587139072,723953657850142859,6⟩,5778207589662721024)
theorem scan23 : (Fast.scan 12 v23.1 v23.2).all values.contains = true := by decide +kernel
def v24 : State × Nat := (⟨18,5778212262587139072,723953640670535819,6⟩,5778212262515835904)
theorem scan24 : (Fast.scan 12 v24.1 v24.2).all values.contains = true := by decide +kernel
def v25 : State × Nat := (⟨54,5769486555489240064,776870936291877003,6⟩,1153296662552380416)
theorem scan25 : (Fast.scan 12 v25.1 v25.2).all values.contains = true := by decide +kernel
def v26 : State × Nat := (⟨53,5769486555489240064,767863737037136011,6⟩,5764982818422916096)
theorem scan26 : (Fast.scan 12 v26.1 v26.2).all values.contains = true := by decide +kernel
def v27 : State × Nat := (⟨40,5833586966697082880,720590234600906891,6⟩,5833569374511038464)
theorem scan27 : (Fast.scan 12 v27.1 v27.2).all values.contains = true := by decide +kernel
def v28 : State × Nat := (⟨46,5833586966697082880,720659503833456779,6⟩,1221883081205743616)
theorem scan28 : (Fast.scan 12 v28.1 v28.2).all values.contains = true := by decide +kernel
def v29 : State × Nat := (⟨34,5833586966697082880,720589152269148299,6⟩,5832460791912333312)
theorem scan29 : (Fast.scan 12 v29.1 v29.2).all values.contains = true := by decide +kernel
end C24Bank.F169
