import SplitMore
import F000Start
namespace C24Bank.F000
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v2 : State × Nat := (⟨58,6052713877711355904,288230379037421771,6⟩,1367839967292686336)
theorem early2 : (extremalMasks literal6 12 24 0 v2.1 v2.2).all values.contains = true := by decide +kernel
end C24Bank.F000
