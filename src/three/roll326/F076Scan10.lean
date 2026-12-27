import F076Start
namespace C24Bank.F076
open C24 SnakePairProgram C3Affine
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v10 : State × Nat := (⟨40,4673624205865254912,2522016891644465291,6⟩,4673619807818743808)
theorem scan10 : (Fast.scan 12 v10.1 v10.2).all values.contains = true := by decide +kernel
def v11 : State × Nat := (⟨58,4671646184312668160,3314649326550044811,6⟩,58829867864817664)
theorem scan11 : (Fast.scan 12 v11.1 v11.2).all values.contains = true := by decide +kernel
def v12 : State × Nat := (⟨51,4671646184312668160,3028670750212018315,6⟩,4634491487386861568)
theorem scan12 : (Fast.scan 12 v12.1 v12.2).all values.contains = true := by decide +kernel
def v13 : State × Nat := (⟨43,4671646184312668160,3026427746491355275,6⟩,4671641786266157056)
theorem scan13 : (Fast.scan 12 v13.1 v13.2).all values.contains = true := by decide +kernel
def v14 : State × Nat := (⟨27,4671646184312668160,3026418950532550795,6⟩,4671646184245559296)
theorem scan14 : (Fast.scan 12 v14.1 v14.2).all values.contains = true := by decide +kernel
def v15 : State × Nat := (⟨48,4959603881714909184,2450802623025041547,6⟩,4953974382180696064)
theorem scan15 : (Fast.scan 12 v15.1 v15.2).all values.contains = true := by decide +kernel
def v16 : State × Nat := (⟨51,4959603881714909184,2452772947862016139,6⟩,4922449184789102592)
theorem scan16 : (Fast.scan 12 v16.1 v16.2).all values.contains = true := by decide +kernel
def v17 : State × Nat := (⟨40,4962127260900655104,2449961496629792907,6⟩,4962122862854144000)
theorem scan17 : (Fast.scan 12 v17.1 v17.2).all values.contains = true := by decide +kernel
def v18 : State × Nat := (⟨43,4962127260900655104,2449969193211187339,6⟩,4962122862854144000)
theorem scan18 : (Fast.scan 12 v18.1 v18.2).all values.contains = true := by decide +kernel
def v19 : State × Nat := (⟨54,5551829225578954752,2337368207410647179,6⟩,939017032362622976)
theorem scan19 : (Fast.scan 12 v19.1 v19.2).all values.contains = true := by decide +kernel
end C24Bank.F076
