import SplitMore
import F000Start
namespace C24Bank.F000
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v0 : State × Nat := (⟨24,6052713877711355904,2902487243,5⟩,5980656283673427968)
theorem early0 : (extremalMasks literal6 12 24 0 v0.1 v0.2).all values.contains = true := by decide +kernel
end C24Bank.F000
