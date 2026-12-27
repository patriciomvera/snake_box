import SplitMore
import F278Start
namespace C24Bank.F278
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v24 : State × Nat := (⟨51,6962704043423568896,75716771067232395,6⟩,6926675246404604928)
theorem early24 : (extremalMasks literal6 12 24 0 v24.1 v24.2).all values.contains = true := by decide +kernel
end C24Bank.F278
