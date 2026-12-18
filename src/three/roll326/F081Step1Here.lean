import SplitMore
import F081Start
namespace C24Bank.F081
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v1 : State × Nat := (⟨58,16981718995226853376,288230376492814475,6⟩,11721510232411602944)
theorem early1 : (extremalMasks literal6 12 24 0 v1.1 v1.2).all values.contains = true := by decide +kernel
end C24Bank.F081
