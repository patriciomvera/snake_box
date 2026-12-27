import SplitMore
import F008Start
namespace C24Bank.F008
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v5_0 : State × Nat := (⟨62,68012716247482368,5620492335277166795,6⟩,49998317738000384)
theorem scan5_0 : (Fast.scan 11 v5_0.1 v5_0.2).all values.contains = true := by decide +kernel
end C24Bank.F008
