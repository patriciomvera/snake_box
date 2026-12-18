import F033Start
namespace C24Bank.F033
open C24 SnakePairProgram C3Affine
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v30 : State × Nat := (⟨34,3600399409842757632,576473966978285771,6⟩,3599273509935915008)
theorem scan30 : (Fast.scan 12 v30.1 v30.2).all values.contains = true := by decide +kernel
def v31 : State × Nat := (⟨40,3600364242650537984,576472850286788811,6⟩,3528289056426565632)
theorem scan31 : (Fast.scan 12 v31.1 v31.2).all values.contains = true := by decide +kernel
def v32 : State × Nat := (⟨45,3600364242650537984,576506935147249867,6⟩,1294503503811837952)
theorem scan32 : (Fast.scan 12 v32.1 v32.2).all values.contains = true := by decide +kernel
def v33 : State × Nat := (⟨45,3600365342162165760,576645473612349643,6⟩,1294504603323465728)
theorem scan33 : (Fast.scan 12 v33.1 v33.2).all values.contains = true := by decide +kernel
end C24Bank.F033
