import SplitMore
import F140Start
namespace C24Bank.F140
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v5 : State × Nat := (⟨51,12372038468830756864,3377701130121355,6⟩,11758985969554948096)
theorem early5 : (extremalMasks literal6 12 24 0 v5.1 v5.2).all values.contains = true := by decide +kernel
end C24Bank.F140
