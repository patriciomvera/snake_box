import SplitMore
import F000Start
namespace C24Bank.F000
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v1 : State × Nat := (⟨18,6052713877711355904,2885972171,5⟩,6051587977804513280)
theorem early1 : (extremalMasks literal6 12 24 0 v1.1 v1.2).all values.contains = true := by decide +kernel
end C24Bank.F000
