import SplitMore
import F018Start
namespace C24Bank.F018
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v19 : State × Nat := (⟨43,1404862723093700608,9223521572784981195,6⟩,1404860524070445056)
theorem early19 : (extremalMasks literal6 12 24 0 v19.1 v19.2).all values.contains = true := by decide +kernel
end C24Bank.F018
