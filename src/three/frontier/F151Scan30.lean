import F151Start
namespace C24Bank.F151
open C24 SnakePairProgram C3Affine
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v30 : State × Nat := (⟨43,9866824314893107200,1224993392564416651,6⟩,9290363562589683712)
theorem scan30 : (Fast.scan 12 v30.1 v30.2).all values.contains = true := by decide +kernel
def v31 : State × Nat := (⟨46,9866824314893107200,1225054965215572107,6⟩,9866824040015200256)
theorem scan31 : (Fast.scan 12 v31.1 v31.2).all values.contains = true := by decide +kernel
def v32 : State × Nat := (⟨34,9866824314893107200,1224984613651263627,6⟩,9865698140108357632)
theorem scan32 : (Fast.scan 12 v32.1 v32.2).all values.contains = true := by decide +kernel
def v33 : State × Nat := (⟨10,9866824314893107200,1224984596471395467,6⟩,9866824314825998336)
theorem scan33 : (Fast.scan 12 v33.1 v33.2).all values.contains = true := by decide +kernel
end C24Bank.F151
