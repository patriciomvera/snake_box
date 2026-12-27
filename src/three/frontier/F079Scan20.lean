import F079Start
namespace C24Bank.F079
open C24 SnakePairProgram C3Affine
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v20 : State × Nat := (⟨18,11579364252588179456,361413870382010507,6⟩,11579364252583985152)
theorem scan20 : (Fast.scan 12 v20.1 v20.2).all values.contains = true := by decide +kernel
def v21 : State × Nat := (⟨43,11599621654818586624,360301164614439051,6⟩,11599619455795331072)
theorem scan21 : (Fast.scan 12 v21.1 v21.2).all values.contains = true := by decide +kernel
def v22 : State × Nat := (⟨34,11599621654818586624,360292385701286027,6⟩,11599621379940679680)
theorem scan22 : (Fast.scan 12 v22.1 v22.2).all values.contains = true := by decide +kernel
def v23 : State × Nat := (⟨51,16771456088219582464,75153819067011211,6⟩,16158966538897195008)
theorem scan23 : (Fast.scan 12 v23.1 v23.2).all values.contains = true := by decide +kernel
def v24 : State × Nat := (⟨53,16771456088219582464,81909218508066955,6⟩,14429584144545873920)
theorem scan24 : (Fast.scan 12 v24.1 v24.2).all values.contains = true := by decide +kernel
def v25 : State × Nat := (⟨51,16762448871784710144,75716769020432523,6⟩,16149959322462322688)
theorem scan25 : (Fast.scan 12 v25.1 v25.2).all values.contains = true := by decide +kernel
def v26 : State × Nat := (⟨54,16762448871784710144,91479367716229259,6⟩,12114733781456257024)
theorem scan26 : (Fast.scan 12 v26.1 v26.2).all values.contains = true := by decide +kernel
def v27 : State × Nat := (⟨34,16762448871784710144,73464986386616459,6⟩,16762444198860292096)
theorem scan27 : (Fast.scan 12 v27.1 v27.2).all values.contains = true := by decide +kernel
def v28 : State × Nat := (⟨18,16762448871784710144,73464969207009419,6⟩,16762448871780515840)
theorem scan28 : (Fast.scan 12 v28.1 v28.2).all values.contains = true := by decide +kernel
def v29 : State × Nat := (⟨53,16755693420804308992,85849868182016139,6⟩,14413821477130600448)
theorem scan29 : (Fast.scan 12 v29.1 v29.2).all values.contains = true := by decide +kernel
end C24Bank.F079
