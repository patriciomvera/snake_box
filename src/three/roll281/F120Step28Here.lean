import SplitMore
import F120Start
namespace C24Bank.F120
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v28 : State × Nat := (⟨43,13524927813410357248,1139112304492683,6⟩,12948464862083678208)
theorem early28 : (extremalMasks literal6 12 24 0 v28.1 v28.2).all values.contains = true := by decide +kernel
end C24Bank.F120
