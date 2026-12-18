import SplitMore
import F158Start
namespace C24Bank.F158
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v8 : State × Nat := (⟨51,1081813012643316736,56294996152721547,6⟩,504789310386471936)
theorem early8 : (extremalMasks literal6 12 24 0 v8.1 v8.2).all values.contains = true := by decide +kernel
end C24Bank.F158
