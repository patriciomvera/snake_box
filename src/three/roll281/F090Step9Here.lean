import SplitMore
import F090Start
namespace C24Bank.F090
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v9 : State × Nat := (⟨48,16901511752250818560,4785074957501579,6⟩,16899822902390554624)
theorem early9 : (extremalMasks literal6 12 24 0 v9.1 v9.2).all values.contains = true := by decide +kernel
end C24Bank.F090
