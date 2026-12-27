import F094Start
namespace C24Bank.F094
open C24 SnakePairProgram C3Affine
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v0 : State × Nat := (⟨60,58847460322181120,4467570830418691211,6⟩,54326268240330752)
theorem scan0 : (Fast.scan 12 v0.1 v0.2).all values.contains = true := by decide +kernel
def v1 : State × Nat := (⟨53,58847460322181120,3323656525066585227,6⟩,18314926234796032)
theorem scan1 : (Fast.scan 12 v1.1 v1.2).all values.contains = true := by decide +kernel
def v2 : State × Nat := (⟨45,58847460322181120,3314684510183933067,6⟩,58829730697183232)
theorem scan2 : (Fast.scan 12 v2.1 v2.2).all values.contains = true := by decide +kernel
def v3 : State × Nat := (⟨29,58847460322181120,3314649326348715147,6⟩,58847460051648512)
theorem scan3 : (Fast.scan 12 v3.1 v3.2).all values.contains = true := by decide +kernel
def v4 : State × Nat := (⟨48,1211522674861277184,1009650741528282251,6⟩,1207019075233906688)
theorem scan4 : (Fast.scan 12 v4.1 v4.2).all values.contains = true := by decide +kernel
def v5 : State × Nat := (⟨53,1211522674861277184,1018376465806312587,6⟩,1170990140773892096)
theorem scan5 : (Fast.scan 12 v5.1 v5.2).all values.contains = true := by decide +kernel
def v6 : State × Nat := (⟨40,1220775065209012224,1008809615133033611,6⟩,1220757473022967808)
theorem scan6 : (Fast.scan 12 v6.1 v6.2).all values.contains = true := by decide +kernel
def v7 : State × Nat := (⟨45,1220775065209012224,1008843699993494667,6⟩,1220757335584014336)
theorem scan7 : (Fast.scan 12 v7.1 v7.2).all values.contains = true := by decide +kernel
def v8 : State × Nat := (⟨29,1220811348555857920,1008806317168575627,6⟩,1220811348285325312)
theorem scan8 : (Fast.scan 12 v8.1 v8.2).all values.contains = true := by decide +kernel
def v9 : State × Nat := (⟨60,23383812313448448,13546827679197611147,6⟩,18862620231598080)
theorem scan9 : (Fast.scan 12 v9.1 v9.2).all values.contains = true := by decide +kernel
end C24Bank.F094
