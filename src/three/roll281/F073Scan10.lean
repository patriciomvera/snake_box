import F073Start
namespace C24Bank.F073
open C24 SnakePairProgram C3Affine
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v10 : State × Nat := (⟨43,3108242612791812096,4630839529236873419,6⟩,2531638923976777728)
theorem scan10 : (Fast.scan 12 v10.1 v10.2).all values.contains = true := by decide +kernel
def v11 : State × Nat := (⟨40,3108242612791812096,4630831832655478987,6⟩,3036165227544584192)
theorem scan11 : (Fast.scan 12 v11.1 v11.2).all values.contains = true := by decide +kernel
end C24Bank.F073
