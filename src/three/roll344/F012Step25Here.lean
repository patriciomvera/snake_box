import SplitMore
import F012Start
namespace C24Bank.F012
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v25 : State × Nat := (⟨45,17261891671482957824,4538990427394251,6⟩,14955905725757652992)
theorem early25 : (extremalMasks literal6 12 24 0 v25.1 v25.2).all values.contains = true := by decide +kernel
end C24Bank.F012
