import SplitMore
import F120Start
namespace C24Bank.F120
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v29 : State × Nat := (⟨40,13524927813410357248,1131415723098251,6⟩,13452850428163129344)
theorem early29 : (extremalMasks literal6 12 24 0 v29.1 v29.2).all values.contains = true := by decide +kernel
end C24Bank.F120
