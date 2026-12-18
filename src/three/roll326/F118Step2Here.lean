import SplitMore
import F118Start
namespace C24Bank.F118
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v2 : State × Nat := (⟨57,11353362953073065984,144115189727412363,6⟩,10704279457755037696)
theorem early2 : (extremalMasks literal6 12 24 0 v2.1 v2.2).all values.contains = true := by decide +kernel
end C24Bank.F118
