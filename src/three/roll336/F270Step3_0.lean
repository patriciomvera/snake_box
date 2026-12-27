import SplitMore
import F270Start
namespace C24Bank.F270
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v3_0 : State × Nat := (⟨55,4830250530389364736,49539598255423627,6⟩,4827998730575679488)
theorem scan3_0 : (Fast.scan 11 v3_0.1 v3_0.2).all values.contains = true := by decide +kernel
end C24Bank.F270
