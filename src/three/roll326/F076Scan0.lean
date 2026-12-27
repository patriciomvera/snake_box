import F076Start
namespace C24Bank.F076
open C24 SnakePairProgram C3Affine
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v0 : State × Nat := (⟨58,80800309412364288,16429131441452929163,6⟩,7612417353973760)
theorem scan0 : (Fast.scan 12 v0.1 v0.2).all values.contains = true := by decide +kernel
def v1 : State × Nat := (⟨54,80800309412364288,16158915463810699403,6⟩,75170534996049920)
theorem scan1 : (Fast.scan 12 v1.1 v1.2).all values.contains = true := by decide +kernel
def v2 : State × Nat := (⟨58,96554111880921088,12393906175328964747,6⟩,23366219822530560)
theorem scan2 : (Fast.scan 12 v2.1 v2.2).all values.contains = true := by decide +kernel
def v3 : State × Nat := (⟨51,96554111880921088,12107927598990938251,6⟩,94865262020657152)
theorem scan3 : (Fast.scan 12 v3.1 v3.2).all values.contains = true := by decide +kernel
def v4 : State × Nat := (⟨43,96554111880921088,12105684595270275211,6⟩,96547514811154432)
theorem scan4 : (Fast.scan 12 v4.1 v4.2).all values.contains = true := by decide +kernel
def v5 : State × Nat := (⟨27,96554111880921088,12105675799311470731,6⟩,96554111813812224)
theorem scan5 : (Fast.scan 12 v5.1 v5.2).all values.contains = true := by decide +kernel
def v6 : State × Nat := (⟨54,366778885750390784,11583258242402275467,6⟩,361149111334076416)
theorem scan6 : (Fast.scan 12 v6.1 v6.2).all values.contains = true := by decide +kernel
def v7 : State × Nat := (⟨51,366778885750390784,11567495643706478731,6⟩,365090035890126848)
theorem scan7 : (Fast.scan 12 v7.1 v7.2).all values.contains = true := by decide +kernel
def v8 : State × Nat := (⟨58,4673624205865254912,2810246168284549259,6⟩,60807889417404416)
theorem scan8 : (Fast.scan 12 v8.1 v8.2).all values.contains = true := by decide +kernel
def v9 : State × Nat := (⟨48,4673624205865254912,2522297267109548171,6⟩,4667994706331041792)
theorem scan9 : (Fast.scan 12 v9.1 v9.2).all values.contains = true := by decide +kernel
end C24Bank.F076
