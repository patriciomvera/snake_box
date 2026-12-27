import F035Start
namespace C24Bank.F035
open C24 SnakePairProgram C3Affine
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v20 : State × Nat := (⟨54,1238550576878329856,9821224890609451211,6⟩,1234046977250959360)
theorem scan20 : (Fast.scan 12 v20.1 v20.2).all values.contains = true := by decide +kernel
def v21 : State × Nat := (⟨34,1238550576878329856,9803210509279838411,6⟩,1238546178831818752)
theorem scan21 : (Fast.scan 12 v21.1 v21.2).all values.contains = true := by decide +kernel
def v22 : State × Nat := (⟨18,1238550576878329856,9803210492100231371,6⟩,1238550576878329856)
theorem scan22 : (Fast.scan 12 v22.1 v22.2).all values.contains = true := by decide +kernel
def v23 : State × Nat := (⟨48,1247557793313202176,9802929017123258571,6⟩,1170996599647903744)
theorem scan23 : (Fast.scan 12 v23.1 v23.2).all values.contains = true := by decide +kernel
def v24 : State × Nat := (⟨53,1247557793313202176,9811654741401288907,6⟩,1243054056244781056)
theorem scan24 : (Fast.scan 12 v24.1 v24.2).all values.contains = true := by decide +kernel
def v25 : State × Nat := (⟨40,1258527603643654144,9799847086030602443,6⟩,1186452417419681792)
theorem scan25 : (Fast.scan 12 v25.1 v25.2).all values.contains = true := by decide +kernel
def v26 : State × Nat := (⟨34,1258527603643654144,9799846003698843851,6⟩,1257401703736811520)
theorem scan26 : (Fast.scan 12 v26.1 v26.2).all values.contains = true := by decide +kernel
def v27 : State × Nat := (⟨40,1258492436451434496,9799844887007346891,6⟩,1186417250227462144)
theorem scan27 : (Fast.scan 12 v27.1 v27.2).all values.contains = true := by decide +kernel
def v28 : State × Nat := (⟨45,1258492436451434496,9799878971867807947,6⟩,1258474706826428416)
theorem scan28 : (Fast.scan 12 v28.1 v28.2).all values.contains = true := by decide +kernel
end C24Bank.F035
