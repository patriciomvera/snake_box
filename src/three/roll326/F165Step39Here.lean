import SplitMore
import F165Start
namespace C24Bank.F165
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v39 : State × Nat := (⟨10,14483013933785677824,72063092183311499,6⟩,14483013933785677824)
theorem early39 : (extremalMasks literal6 12 24 0 v39.1 v39.2).all values.contains = true := by decide +kernel
end C24Bank.F165
