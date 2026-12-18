import SplitMore
import F000Start
namespace C24Bank.F000
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v1_0 : State × Nat := (⟨50,6051587977804513280,1125902792814795,6⟩,6031040287324766208)
theorem early1_0 : (extremalMasks literal6 11 24 0 v1_0.1 v1_0.2).all values.contains = true := by decide +kernel
end C24Bank.F000
