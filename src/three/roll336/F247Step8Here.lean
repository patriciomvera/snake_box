import SplitMore
import F247Start
namespace C24Bank.F247
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v8 : State × Nat := (⟨51,1946257833196524544,21392100921737355,6⟩,1369234130939679744)
theorem early8 : (extremalMasks literal6 12 24 0 v8.1 v8.2).all values.contains = true := by decide +kernel
end C24Bank.F247
