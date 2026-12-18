import SplitMore
import F118Start
namespace C24Bank.F118
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v0 : State × Nat := (⟨24,11353362953073065984,1668333707,5⟩,11281305359035138048)
theorem early0 : (extremalMasks literal6 12 24 0 v0.1 v0.2).all values.contains = true := by decide +kernel
end C24Bank.F118
