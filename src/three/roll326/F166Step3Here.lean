import SplitMore
import F166Start
namespace C24Bank.F166
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v3 : State × Nat := (⟨60,125853897667379200,5764607524879769739,6⟩,49275111816036352)
theorem early3 : (extremalMasks literal6 12 24 0 v3.1 v3.2).all values.contains = true := by decide +kernel
end C24Bank.F166
