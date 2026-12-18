import SplitMore
import F184Start
namespace C24Bank.F184
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v17 : State × Nat := (⟨48,364896522935206912,11568340068368162955,6⟩,288335329269908480)
theorem early17 : (extremalMasks literal6 12 24 0 v17.1 v17.2).all values.contains = true := by decide +kernel
end C24Bank.F184
