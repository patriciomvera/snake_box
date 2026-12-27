import SplitMore
import F165Start
namespace C24Bank.F165
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v36 : State × Nat := (⟨43,14483013933785677824,72071888276332683,6⟩,13906553181482254336)
theorem early36 : (extremalMasks literal6 12 24 0 v36.1 v36.2).all values.contains = true := by decide +kernel
end C24Bank.F165
