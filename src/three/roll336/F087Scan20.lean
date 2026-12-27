import F087Start
namespace C24Bank.F087
open C24 SnakePairProgram C3Affine
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v20 : State × Nat := (⟨45,15059210819674832896,144152571706131595,6⟩,15059193090049835008)
theorem scan20 : (Fast.scan 12 v20.1 v20.2).all values.contains = true := by decide +kernel
end C24Bank.F087
