import SplitMore
import F009Start
namespace C24Bank.F009
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v3 : State × Nat := (⟨51,6987237188670849024,578712552603668683,6⟩,6949519541791621120)
theorem early3 : (extremalMasks literal6 12 24 0 v3.1 v3.2).all values.contains = true := by decide +kernel
end C24Bank.F009
