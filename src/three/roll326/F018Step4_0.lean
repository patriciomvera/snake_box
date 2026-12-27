import SplitMore
import F018Start
namespace C24Bank.F018
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v4_0 : State × Nat := (⟨44,6052566405714280448,52779443840203,6⟩,4899643732876328960)
theorem scan4_0 : (Fast.scan 11 v4_0.1 v4_0.2).all values.contains = true := by decide +kernel
end C24Bank.F018
