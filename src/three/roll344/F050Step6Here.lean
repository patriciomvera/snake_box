import SplitMore
import F050Start
namespace C24Bank.F050
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v6 : State × Nat := (⟨45,135001559532568576,2305878195431293131,6⟩,134840893395959808)
theorem early6 : (extremalMasks literal6 12 24 0 v6.1 v6.2).all values.contains = true := by decide +kernel
end C24Bank.F050
