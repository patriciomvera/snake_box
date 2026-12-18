import SplitMore
import F109Start
namespace C24Bank.F109
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v5 : State × Nat := (⟨45,134861096922120192,2305878195431325835,6⟩,134841168273866752)
theorem early5 : (extremalMasks literal6 12 24 0 v5.1 v5.2).all values.contains = true := by decide +kernel
end C24Bank.F109
